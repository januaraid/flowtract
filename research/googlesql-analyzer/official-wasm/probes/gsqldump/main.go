// gsqldump: feasibility prototype. Analyzes every cases/*.sql of a corpus with the
// GoogleSQL analyzer as packaged by the third-party module goccy/go-googlesql
// (official C++ source compiled to wasm32-wasip1, transpiled to Go). Not product code.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime/debug"
	"sort"
	"strings"
	"time"

	googlesql "github.com/goccy/go-googlesql"
)

type colSpec struct {
	Name string `json:"name"`
	Type string `json:"type"`
	Mode string `json:"mode,omitempty"`
}
type tableSpec struct {
	Dataset        string    `json:"dataset"`
	Name           string    `json:"name"`
	Columns        []colSpec `json:"columns"`
	PseudoColumns  []colSpec `json:"pseudo_columns"`
	WildcardFamily string    `json:"wildcard_family"`
}
type argSpec struct {
	Name string `json:"name"`
	Type string `json:"type"`
}
type funcSpec struct {
	Dataset   string    `json:"dataset"`
	Name      string    `json:"name"`
	Language  string    `json:"language"`
	Arguments []argSpec `json:"arguments"`
	Returns   string    `json:"returns"`
	Body      string    `json:"body"`
}
type schemaSpec struct {
	Project   string      `json:"project"`
	Tables    []tableSpec `json:"tables"`
	Functions []funcSpec  `json:"functions"`
}
type paramSpec struct {
	Name string `json:"name"`
	Type string `json:"type"`
}
type caseSpec struct {
	File       string      `json:"file"`
	Parameters []paramSpec `json:"parameters"`
}

type outCol struct {
	Name string `json:"name"`
	Type string `json:"type"`
}
type stmtResult struct {
	Index         int      `json:"index"`
	Verdict       string   `json:"verdict"` // accepted | rejected
	Error         string   `json:"error,omitempty"`
	NodeKind      string   `json:"node_kind,omitempty"`
	OutputColumns []outCol `json:"output_columns,omitempty"`
	ASTFile       string   `json:"ast_file,omitempty"`
	Micros        int64    `json:"-"`
}
type caseResult struct {
	Case       string       `json:"case"`
	Verdict    string       `json:"verdict"`
	Error      string       `json:"error,omitempty"`
	Statements []stmtResult `json:"statements"`
}

type env struct {
	tf      *googlesql.TypeFactory
	lang    *googlesql.LanguageOptions
	opts    *googlesql.AnalyzerOptions
	root    *googlesql.SimpleCatalog
	subs    map[string]*googlesql.SimpleCatalog
	keep    []any
	mode    string
	emulate bool
}

func must(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, "fatal:", err)
		debug.PrintStack()
		os.Exit(5)
	}
}

func (e *env) sub(path []string) *googlesql.SimpleCatalog {
	cur := e.root
	key := ""
	for _, p := range path {
		key += "\x00" + strings.ToLower(p)
		c, ok := e.subs[key]
		if !ok {
			var err error
			c, err = googlesql.NewSimpleCatalog(p, e.tf)
			must(err)
			must(cur.AddCatalog2(p, c))
			e.subs[key] = c
			e.keep = append(e.keep, c)
		}
		cur = c
	}
	return cur
}

func newEnv(mode string, emulate bool) *env {
	e := &env{subs: map[string]*googlesql.SimpleCatalog{}, mode: mode, emulate: emulate}
	var err error
	e.tf, err = googlesql.NewTypeFactory()
	must(err)
	e.lang, err = googlesql.NewLanguageOptions()
	must(err)
	switch mode {
	case "max":
		must(e.lang.EnableMaximumLanguageFeatures())
	case "dev":
		must(e.lang.EnableMaximumLanguageFeaturesForDevelopment())
	case "default":
	default:
		must(fmt.Errorf("unknown -features %q", mode))
	}
	must(e.lang.SetProductMode(googlesql.ProductModeProductExternal))
	must(e.lang.SetSupportsAllStatementKinds())
	e.root, err = googlesql.NewSimpleCatalog("root", e.tf)
	must(err)
	must(e.root.AddBuiltinFunctionsAndTypes(&googlesql.BuiltinFunctionOptions{LanguageOptions: e.lang}))
	e.opts, err = googlesql.NewAnalyzerOptions2()
	must(err)
	must(e.opts.SetLanguage(e.lang))
	must(e.opts.SetErrorMessageMode(googlesql.ErrorMessageModeErrorMessageOneLine))
	return e
}

func (e *env) column(table string, c colSpec, pseudo bool) (*googlesql.SimpleColumn, error) {
	ts := c.Type
	if strings.EqualFold(c.Mode, "REPEATED") && !strings.HasPrefix(strings.ToUpper(ts), "ARRAY<") {
		ts = "ARRAY<" + ts + ">"
	}
	ty, err := googlesql.AnalyzeType(ts, e.opts, e.root, e.tf)
	if err != nil {
		return nil, fmt.Errorf("table %s column %s type %q: %w", table, c.Name, ts, err)
	}
	col, err := googlesql.NewSimpleColumn(table, c.Name, ty, pseudo, !pseudo)
	if err != nil {
		return nil, err
	}
	e.keep = append(e.keep, col, ty)
	return col, nil
}

// register makes one object reachable the ways BigQuery allows a name to be written:
// project.dataset.name and dataset.name, each as separate path parts and as one quoted identifier.
// A bare name is NOT registered (the corpus has no default dataset).
func registerPaths(project, dataset, name string, add func(cat *googlesql.SimpleCatalog, leaf string) error, e *env) error {
	if err := add(e.sub([]string{project, dataset}), name); err != nil {
		return err
	}
	if err := add(e.sub([]string{dataset}), name); err != nil {
		return err
	}
	if err := add(e.root, project+"."+dataset+"."+name); err != nil {
		return err
	}
	if err := add(e.root, dataset+"."+name); err != nil {
		return err
	}
	return add(e.sub([]string{project}), dataset+"."+name)
}

func (e *env) addTable(project string, t tableSpec, nameOverride string, extraPseudo []colSpec) error {
	name := t.Name
	if nameOverride != "" {
		name = nameOverride
	}
	full := project + "." + t.Dataset + "." + name
	tbl, err := googlesql.NewSimpleTable(full, 0)
	if err != nil {
		return err
	}
	for _, c := range t.Columns {
		col, err := e.column(full, c, false)
		if err != nil {
			return err
		}
		if err := tbl.AddColumn2(col, false); err != nil {
			return err
		}
	}
	if e.emulate {
		for _, c := range append(append([]colSpec{}, t.PseudoColumns...), extraPseudo...) {
			col, err := e.column(full, c, true)
			if err != nil {
				return err
			}
			if err := tbl.AddColumn2(col, false); err != nil {
				return err
			}
		}
	}
	e.keep = append(e.keep, tbl)
	return registerPaths(project, t.Dataset, name, func(cat *googlesql.SimpleCatalog, leaf string) error {
		return cat.AddTable2(leaf, tbl)
	}, e)
}

func (e *env) addSchema(sc *schemaSpec) error {
	seenFamily := map[string]bool{}
	for _, t := range sc.Tables {
		if err := e.addTable(sc.Project, t, "", nil); err != nil {
			return err
		}
		if e.emulate && t.WildcardFamily != "" && !seenFamily[t.Dataset+"."+t.WildcardFamily] {
			seenFamily[t.Dataset+"."+t.WildcardFamily] = true
			// catalog-side emulation of BigQuery wildcard tables: one table named "<prefix>*"
			if err := e.addTable(sc.Project, t, t.WildcardFamily+"*", []colSpec{{Name: "_TABLE_SUFFIX", Type: "STRING"}}); err != nil {
				return err
			}
		}
	}
	for _, f := range sc.Functions {
		args := []string{}
		for _, a := range f.Arguments {
			args = append(args, a.Name+" "+a.Type)
		}
		ddl := fmt.Sprintf("CREATE FUNCTION `%s.%s.%s`(%s) RETURNS %s AS (%s)", sc.Project, f.Dataset, f.Name, strings.Join(args, ", "), f.Returns, f.Body)
		out, err := googlesql.AnalyzeStatement(ddl, e.opts, e.root, e.tf)
		if err != nil {
			return fmt.Errorf("schema function %s: %w", f.Name, err)
		}
		stmt, err := out.ResolvedStatement()
		if err != nil {
			return err
		}
		e.keep = append(e.keep, out)
		fn, err := e.makeFunction(stmt, []string{sc.Project, f.Dataset, f.Name})
		if err != nil {
			return err
		}
		if err := registerPaths(sc.Project, f.Dataset, f.Name, func(cat *googlesql.SimpleCatalog, leaf string) error {
			return cat.AddFunction2(leaf, fn)
		}, e); err != nil {
			return err
		}
	}
	return nil
}

type namePather interface{ NamePath() ([]string, error) }

func (e *env) makeFunction(stmt googlesql.ResolvedStatementNode, path []string) (*googlesql.Function, error) {
	cf, ok := stmt.(*googlesql.ResolvedCreateFunctionStmt)
	if !ok {
		return nil, fmt.Errorf("not a CREATE FUNCTION statement")
	}
	sig, err := cf.Signature()
	if err != nil {
		return nil, err
	}
	agg, _ := cf.IsAggregate()
	mode := googlesql.FunctionEnums_ModeScalar
	if agg {
		mode = googlesql.FunctionEnums_ModeAggregate
	}
	fn, err := googlesql.NewFunction2(path, "flowtract_udf", mode, []*googlesql.FunctionSignature{sig})
	if err != nil {
		return nil, err
	}
	e.keep = append(e.keep, fn, sig)
	return fn, nil
}

func (e *env) registerFunction(stmt googlesql.ResolvedStatementNode) error {
	cf, ok := stmt.(*googlesql.ResolvedCreateFunctionStmt)
	if !ok {
		return nil
	}
	np, ok := any(cf).(namePather)
	if !ok {
		return fmt.Errorf("binding exposes no NamePath on ResolvedCreateFunctionStmt")
	}
	path, err := np.NamePath()
	if err != nil {
		return err
	}
	fn, err := e.makeFunction(stmt, path)
	if err != nil {
		return err
	}
	return e.sub(path[:len(path)-1]).AddFunction2(path[len(path)-1], fn)
}

type typeNamer interface {
	TypeName(mode googlesql.ProductMode) (string, error)
}

func typeName(ty googlesql.Googlesql_TypeNode) (string, error) {
	if tn, ok := ty.(typeNamer); ok {
		return tn.TypeName(googlesql.ProductModeProductExternal)
	}
	return ty.DebugString(false)
}

type colLister interface {
	OutputColumnList() ([]*googlesql.ResolvedOutputColumn, error)
}

func outputColumns(stmt any) ([]outCol, error) {
	cl, ok := stmt.(colLister)
	if !ok {
		return nil, nil
	}
	list, err := cl.OutputColumnList()
	if err != nil {
		return nil, err
	}
	res := []outCol{}
	for _, oc := range list {
		name, err := oc.Name()
		if err != nil {
			return nil, err
		}
		rc, err := oc.Column()
		if err != nil {
			return nil, err
		}
		ty, err := rc.Type()
		if err != nil {
			return nil, err
		}
		tn, err := typeName(ty)
		if err != nil {
			return nil, err
		}
		res = append(res, outCol{Name: name, Type: tn})
	}
	return res, nil
}

func (e *env) runCase(name, sql, astDir string, registerUDF bool) caseResult {
	cr := caseResult{Case: name, Verdict: "accepted", Statements: []stmtResult{}}
	loc, err := googlesql.NewParseResumeLocationFromString(sql)
	if err != nil {
		cr.Verdict, cr.Error = "error", err.Error()
		return cr
	}
	for i := 0; i < 1000; i++ {
		pos, err := loc.BytePosition()
		if err != nil {
			cr.Verdict, cr.Error = "error", err.Error()
			return cr
		}
		rest := strings.TrimSpace(sql[pos:])
		if rest == "" || rest == ";" {
			break
		}
		sr := stmtResult{Index: i}
		t0 := time.Now()
		out, err := googlesql.AnalyzeNextStatement(loc, e.opts, e.root, e.tf)
		sr.Micros = time.Since(t0).Microseconds()
		if err != nil {
			sr.Verdict, sr.Error = "rejected", err.Error()
			cr.Statements = append(cr.Statements, sr)
			cr.Verdict, cr.Error = "rejected", err.Error()
			return cr
		}
		stmt, err := out.ResolvedStatement()
		if err != nil || stmt == nil {
			sr.Verdict, sr.Error = "rejected", fmt.Sprint("no resolved statement: ", err)
			cr.Statements = append(cr.Statements, sr)
			cr.Verdict, cr.Error = "rejected", sr.Error
			return cr
		}
		sr.Verdict = "accepted"
		sr.NodeKind, _ = stmt.NodeKindString()
		dbg, err := stmt.DebugString()
		if err != nil {
			sr.Error = "DebugString: " + err.Error()
		} else {
			sr.ASTFile = fmt.Sprintf("%s.%d.ast.txt", name, i)
			must(os.WriteFile(filepath.Join(astDir, sr.ASTFile), []byte(dbg), 0o644))
		}
		cols, err := outputColumns(stmt)
		if err != nil {
			sr.Error += " output columns: " + err.Error()
		}
		sr.OutputColumns = cols
		if registerUDF {
			if err := e.registerFunction(stmt); err != nil {
				sr.Error += " register function: " + err.Error()
			}
		}
		e.keep = append(e.keep, out)
		cr.Statements = append(cr.Statements, sr)
	}
	return cr
}

func main() {
	schemaPath := flag.String("schema", "", "schema json")
	casesDir := flag.String("cases", "", "directory with *.sql")
	outDir := flag.String("out", "", "output directory")
	features := flag.String("features", "max", "max | dev | default")
	timing := flag.String("timing", "", "write timings json here (kept out of results.json for determinism)")
	casesJSON := flag.String("cases-json", "", "cases.json of the corpus (query parameters)")
	emulate := flag.Bool("emulate-bq-catalog", true, "register pseudo-columns and wildcard tables of the schema in the catalog")
	flag.Parse()
	tStart := time.Now()
	must(googlesql.Init())
	tInit := time.Since(tStart)
	astDir := filepath.Join(*outDir, "ast")
	must(os.MkdirAll(astDir, 0o755))

	var schema schemaSpec
	if *schemaPath != "" {
		b, err := os.ReadFile(*schemaPath)
		must(err)
		must(json.Unmarshal(b, &schema))
	}
	files, err := filepath.Glob(filepath.Join(*casesDir, "*.sql"))
	must(err)
	sort.Strings(files)
	params := map[string][]paramSpec{}
	if *casesJSON != "" {
		b, err := os.ReadFile(*casesJSON)
		must(err)
		var cs []caseSpec
		must(json.Unmarshal(b, &cs))
		for _, c := range cs {
			params[c.File] = c.Parameters
		}
	}
	results := []caseResult{}
	type tm struct {
		Case   string  `json:"case"`
		Micros []int64 `json:"stmt_micros"`
	}
	timings := []tm{}
	tEnv := time.Duration(0)
	for _, f := range files {
		// fresh catalog per case: a CREATE FUNCTION of one case must not leak into the next
		t0 := time.Now()
		e := newEnv(*features, *emulate)
		must(e.addSchema(&schema))
		tEnv += time.Since(t0)
		b, err := os.ReadFile(f)
		must(err)
		name := strings.TrimSuffix(filepath.Base(f), ".sql")
		for _, p := range params["cases/"+filepath.Base(f)] {
			ty, err := googlesql.AnalyzeType(p.Type, e.opts, e.root, e.tf)
			must(err)
			must(e.opts.AddQueryParameter(p.Name, ty))
			e.keep = append(e.keep, ty)
		}
		cr := e.runCase(name, string(b), astDir, true)
		results = append(results, cr)
		t := tm{Case: name}
		for _, s := range cr.Statements {
			t.Micros = append(t.Micros, s.Micros)
		}
		timings = append(timings, t)
	}
	lo := newEnv(*features, *emulate)
	feat, _ := lo.lang.GetEnabledLanguageFeaturesAsString()
	doc := map[string]any{
		"tool":             "gsqldump (prototype) over github.com/goccy/go-googlesql v0.4.0",
		"upstream_commit":  "36dd14aa0657ea299725504bc0f938732f58f380",
		"product_mode":     "PRODUCT_EXTERNAL",
		"features":         *features,
		"emulate_bq_catalog": *emulate,
		"enabled_features": feat,
		"cases":            results,
	}
	b, err := json.MarshalIndent(doc, "", " ")
	must(err)
	must(os.WriteFile(filepath.Join(*outDir, "results.json"), append(b, '\n'), 0o644))
	if *timing != "" {
		tb, _ := json.MarshalIndent(map[string]any{
			"init_ms": tInit.Milliseconds(), "catalog_setup_total_ms": tEnv.Milliseconds(),
			"total_ms": time.Since(tStart).Milliseconds(), "cases": timings}, "", " ")
		must(os.WriteFile(*timing, tb, 0o644))
	}
	acc := 0
	for _, r := range results {
		if r.Verdict == "accepted" {
			acc++
		}
	}
	fmt.Printf("cases=%d accepted=%d rejected=%d init=%s total=%s peak_working_set_mb=%d\n", len(results), acc, len(results)-acc, tInit, time.Since(tStart), peakWorkingSetMB())
}
