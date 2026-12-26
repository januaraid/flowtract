//! The trust boundary of `flowtract translate` on this side: the loop between the shell, the analyzer module
//! and the translator. What a translation is, is decided by the Lean translator and is not a matter of this
//! test.
//!
//! The Lean executables are replaced by stand-ins, and this program is its own stand-in (it is not shipped):
//! started with the environment variable `FT_MOCK` it plays `flowtract-model --schemas` (when it gets that
//! argument) or `flowtract-translate` (otherwise), in the way the variable names. Started without it, it runs
//! the checks (`harness = false`: there is no test framework around `main`).
//!
//! The stand-in translator of the mode `ok` has the conversation (`--converse`: a line in, a line out, while its
//! standard input stays open): it asks for two requests of the analyzer self-test, then for a third, and ends with a
//! text that states what arrived, so that the checks can compare it with what was sent. The modes `rounds` and
//! `broken` give no translation there, and the same is asked in rounds; every other mode is about the rounds, except
//! `silent` and `deaf`, which never answer in the conversation. The checks that run the analyzer module need a build with a bundle
//! (`FLOWTRACT_ANALYZER_BUNDLE` at build time); without one they are skipped, and the program says so.

use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use flowtract_cli::{translate, Outcome, Tools};
use flowtract_core::read::sha256_hex;
use flowtract_core::value::{parse, Value};

const SCHEMAS: &str = "{\"schema\":\"flowtract-schemas/1\",\"tables\":[]}\n";
const ANALYZE: &[u8] = include_bytes!("../../flowtract-analyzer/tests/data/a01_select_columns.request.pb");
const TABLE_NAMES: &[u8] = include_bytes!("../../flowtract-analyzer/tests/data/t01_join.request.pb");
const GARBAGE: &[u8] = include_bytes!("../../flowtract-analyzer/tests/data/i04_garbage.request.pb");

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{:02x}", b)).collect()
}

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len() / 2).map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::str).unwrap_or_else(|| panic!("no text {}", key))
}

// ---------------------------------------------------------------------------------------------------------
// the stand-ins

fn need(left: usize, requests: &[(&str, &str, &str)]) -> String {
    let items: Vec<String> = requests.iter().map(|(id, entry, payload)| format!("{{\"id\":\"{}\",\"entry\":\"{}\",\"payload\":\"{}\"}}", id, entry, payload)).collect();
    format!("{{\"schema\":\"flowtract-translate-step/1\",\"kind\":\"need\",\"roundsLeft\":{},\"requests\":[{}]}}", left, items.join(","))
}

/// The time limit, in seconds, of the runs whose translator never answers: long enough for what comes before it (the build of
/// the small project).
const SHORT: u64 = 15;

/// The answer `proceed` with the limits of the run and the ends of a stopped run.
fn proceed(seconds: u64, megabytes: u64) -> String {
    format!(
        "{{\"schema\":\"flowtract-translate-step/1\",\"kind\":\"proceed\",\"limits\":{{\"timeSeconds\":{},\"memoryMegabytes\":{}}},\"interrupted\":{{\"time\":{{\"exit\":5,\"stdout\":\"\",\"stderr\":\"stopped by the time limit\\n\"}},\"memory\":{{\"exit\":5,\"stdout\":\"\",\"stderr\":\"stopped by the memory limit\\n\"}},\"buildMemory\":{{\"exit\":5,\"stdout\":\"\",\"stderr\":\"a build reached the memory limit\\n\"}}}},\"build\":{{\"failed\":3,\"noStatus\":5}}}}\n",
        seconds, megabytes
    )
}

/// A program that does not end on its own.
fn hang() -> ! {
    loop {
        std::thread::sleep(std::time::Duration::from_secs(1));
    }
}

fn with_file(step: String, name: &str, content: &str) -> String {
    let mut out = step;
    out.pop();
    out.push_str(",\"file\":{\"name\":");
    Value::s(name).write(&mut out);
    out.push_str(",\"content\":");
    Value::s(content).write(&mut out);
    out.push_str("}}");
    out
}

fn last(exit: &str, stdout: &str, stderr: &str) -> String {
    let mut out = String::from("{\"schema\":\"flowtract-translate-step/1\",\"kind\":\"final\",\"exit\":");
    out.push_str(exit);
    out.push_str(",\"stdout\":");
    Value::s(stdout).write(&mut out);
    out.push_str(",\"stderr\":");
    Value::s(stderr).write(&mut out);
    out.push('}');
    out
}

/// What arrived, as the stand-in translator states it.
fn seen(doc: &Value) -> String {
    let bundle = doc.get("bundle").unwrap();
    let runtime = bundle.get("runtime").unwrap();
    let number = |v: &Value, key: &str| match v.get(key) {
        Some(Value::Num(n)) => n.clone(),
        other => panic!("no number {}: {:?}", key, other),
    };
    let mut out = String::new();
    for key in ["schema", "framework", "dialect", "engine", "target", "format", "schemasSha256"] {
        out.push_str(&format!("{}={}\n", key, s(doc, key)));
    }
    out.push_str(&format!("read={} {}\n", s(doc.get("read").unwrap(), "schema"), doc.get("read").unwrap().get("artifacts").unwrap().arr().len()));
    out.push_str(&format!("schemas={}\n", doc.get("schemas").unwrap().text()));
    out.push_str(&format!("module={}\n", s(bundle, "moduleSha256")));
    out.push_str(&format!("descriptor={} {}\n", s(bundle, "descriptorSha256"), sha256_hex(&unhex(s(doc, "descriptor")))));
    out.push_str(&format!("identity={}\n", sha256_hex(s(bundle, "identity").as_bytes())));
    out.push_str(&format!("abi={}\n", number(bundle, "abiVersion")));
    out.push_str(&format!(
        "runtime={} {} stack={} memory={} fuel={} fresh={:?} code={} nan={:?} machine={} {:?}\n",
        s(runtime, "name"),
        s(runtime, "version"),
        number(runtime, "maxWasmStack"),
        number(runtime, "memoryLimit"),
        number(runtime, "fuel"),
        runtime.get("freshInstancePerCall").unwrap(),
        s(runtime, "machineCode"),
        runtime.get("nanCanonicalization").unwrap(),
        s(bundle.get("machine").unwrap(), "architecture"),
        bundle.get("machine").unwrap().get("cpuFeatures").unwrap()
    ));
    for r in doc.get("responses").unwrap().arr() {
        out.push_str(&format!("response {} status={} payload={}\n", s(r, "id"), number(r, "status"), sha256_hex(&unhex(s(r, "payload")))));
    }
    out.push_str("no line end after this");
    out
}

/// The conversation of the stand-in translator (`Translator.converse`): the hand-over is the first line, the answers of the
/// analyzer to every step `need` are one line, and the last line is the end or says that the rounds are to follow.
fn converse(mode: &str) -> i32 {
    // that the run came as far as this, for the checks of a translator that does not answer
    let reached = || {
        if let Some(file) = std::env::var_os("FT_MOCK_REACHED") {
            std::fs::write(file, mode).unwrap();
        }
    };
    if mode == "deaf" {
        reached();
        hang();
    }
    let line = || {
        let mut text = String::new();
        std::io::stdin().lock().read_line(&mut text).unwrap();
        assert!(text.ends_with('\n'), "a line");
        text.trim_end().to_string()
    };
    let say = |step: &str| {
        println!("{}", step);
        std::io::stdout().flush().unwrap();
    };
    let head = line();
    let head = head.strip_suffix("]}").filter(|h| h.ends_with("\"responses\":[")).expect("the hand-over has no answers");
    if mode == "silent" {
        reached();
        hang();
    }
    if !["ok", "broken"].contains(&mode) {
        say("{\"schema\":\"flowtract-translate-step/1\",\"kind\":\"rounds\",\"why\":\"the stand-in knows no conversation in this mode\"}");
        return 0;
    }
    let mut answers: Vec<String> = Vec::new();
    loop {
        let doc = parse(&format!("{}{}]}}", head, answers.join(","))).expect("the hand-over is JSON without a repeated key");
        let step = ok_step(&doc);
        if !step.contains("\"kind\":\"need\"") {
            // the end of a conversation names the answers it was made from
            say(&format!("{},\"used\":[\"q1\",\"q2\",\"q3\"]}}", step.strip_suffix('}').unwrap()));
            return 0;
        }
        // a step `need` of the conversation has the schema of `assess` and no number of rounds
        say(&step.replace("flowtract-translate-step/1", "flowtract-assess-step/1").replace("\"roundsLeft\":1,", "").replace("\"roundsLeft\":0,", ""));
        let more = line();
        if mode == "broken" {
            return 7;
        }
        // only the answers to this step
        let more = more.strip_prefix("{\"responses\":[").and_then(|m| m.strip_suffix("]}")).expect("the answers");
        answers.push(more.to_string());
    }
}

/// What the stand-in translator says when the answers in `doc` have arrived: two requests, one more, the end.
fn ok_step(doc: &Value) -> String {
    let to_file = doc.get("read").unwrap().get("options").unwrap().arr().iter().any(|p| p.arr()[0].str() == Some("out"));
    match doc.get("responses").unwrap().arr().len() {
        0 => need(1, &[("q1", "ft_analyze", &hex(ANALYZE)), ("q2", "ft_extract_table_names", &hex(TABLE_NAMES))]),
        2 => need(0, &[("q3", "ft_analyze", &hex(GARBAGE))]),
        3 if to_file => with_file(last("0", "", "a note of the translator\n"), "answer.txt", &seen(doc)),
        3 => last("0", &seen(doc), "a note of the translator\n"),
        n => panic!("stand-in: {} answers", n),
    }
}

fn stand_in(mode: &str) -> i32 {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--write-effects") {
        // the judgement of the writes: a stand-in for `Effects.writeEffect` that knows no generated file
        let mut text = String::new();
        std::io::stdin().read_to_string(&mut text).unwrap();
        let doc = parse(&text).expect("the document is JSON");
        let overwrite = matches!(doc.get("overwrite"), Some(Value::Bool(true)));
        let effects: Vec<String> = doc
            .get("files")
            .unwrap()
            .arr()
            .iter()
            .map(|f| {
                let effect = match (f.get("existing"), f.get("input")) {
                    (Some(Value::Null), _) => "create",
                    (_, Some(Value::Bool(false))) if overwrite => "replace",
                    _ => "none",
                };
                format!("{{\"name\":\"{}\",\"effect\":\"{}\"}}", s(f, "name"), effect)
            })
            .collect();
        print!("{{\"effects\":[{}]}}", effects.join(","));
        std::io::stdout().flush().unwrap();
        return 0;
    }
    if args.iter().any(|a| a == "--schemas") {
        // flowtract-model --root <module>... --lib <dir> --schemas <Constant>
        if mode == "slow-model" {
            hang();
        }
        if mode == "model-refuses" {
            eprintln!("the constant is not a list of schemas");
            return 3;
        }
        assert_eq!(args[args.len() - 2..], ["--schemas".to_string(), "Shop.schemas".to_string()]);
        assert_eq!(args[..2], ["--root".to_string(), "Shop".to_string()]);
        assert!(Path::new("flowtract.toml").is_file(), "started in the project directory");
        print!("{}", SCHEMAS);
        return 0;
    }
    if args == ["--converse"] {
        return converse(mode);
    }
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let doc = parse(&text).expect("the input document is JSON without a repeated key");
    if args == ["--check-options"] {
        // the options as typed: an array of pairs
        let pairs: Vec<(&str, &str)> = doc.arr().iter().map(|p| (p.arr()[0].str().unwrap(), p.arr()[1].str().unwrap())).collect();
        let step = match mode {
            "wrong-use" => last("2", "", "wrong use\n"),
            "crash-at-once" => return 7,
            "old-proceed" => "{\"schema\":\"flowtract-translate-step/1\",\"kind\":\"proceed\"}\n".to_string(),
            "slow" | "slow-model" => proceed(1, 8192),
            "silent" | "deaf" => proceed(SHORT, 8192),
            "hungry" => proceed(3600, 256),
            _ => {
                assert!(pairs.contains(&("framework", "dataform")) && pairs.iter().any(|(k, _)| *k == "project"));
                proceed(3600, 8192)
            }
        };
        print!("{}", step);
        return 0;
    }
    assert!(args.is_empty(), "the translator gets no argument in a round");
    let rounds = doc.get("responses").unwrap().arr().len();
    let garbage = hex(GARBAGE);
    let step = match (mode, rounds) {
        ("rounds" | "broken", _) => ok_step(&doc),
        ("slow", _) => hang(),
        ("hungry", _) => {
            // up to twice the memory limit of the run (256 MB), in small steps and written to, so that it is
            // really used and a sample sees it grow; then it ends on its own, with a status no limit gives
            let mut held: Vec<Vec<u8>> = Vec::new();
            for _ in 0..512 {
                held.push(vec![1u8; 1 << 20]);
                std::thread::sleep(std::time::Duration::from_millis(4));
            }
            return 9;
        }
        ("file-and-exit4", _) => with_file(last("4", "", ""), "answer.txt", "x"),
        ("file-outside", _) => with_file(last("0", "", ""), "../answer.txt", "x"),
        ("file-always", _) => with_file(last("0", "", ""), "answer.txt", "x"),
        ("exit4", _) => last("4", "{\"outcome\":\"unsupported\"}\n", "outside the supported range\n"),
        ("exit2", _) => last("2", "", "wrong use\n"),
        ("garbage", _) => "this is not a step".to_string(),
        ("other-schema", _) => last("0", "", "").replace("step/1", "step/2"),
        ("crash", _) => return 7,
        ("same-id", 0) => need(5, &[("q1", "ft_analyze", &garbage)]),
        ("same-id", _) => need(4, &[("q1", "ft_analyze", &garbage)]),
        ("no-request", _) => need(0, &[]),
        // the same number of rounds left in every round
        ("no-end", n) => need(3, &[(&format!("q{}", n), "ft_analyze", &garbage)]),
        // more rounds left than before
        ("rising", n) => need(n, &[(&format!("q{}", n), "ft_analyze", &garbage)]),
        ("after-zero", n) => need(0, &[(&format!("q{}", n), "ft_analyze", &garbage)]),
        ("no-rounds-left", _) => need(0, &[("q1", "ft_analyze", &garbage)]).replace("\"roundsLeft\":0,", ""),
        ("other-entry", _) => need(0, &[("q1", "malloc", "00")]),
        ("upper-case-hex", _) => need(0, &[("q1", "ft_analyze", "FF")]),
        ("exit1", _) => last("1", "", ""),
        (m, n) => panic!("stand-in: mode {} round {}", m, n),
    };
    print!("{}", step);
    std::io::stdout().flush().unwrap();
    0
}

// ---------------------------------------------------------------------------------------------------------
// the checks

struct Case {
    tools: Tools,
    project: PathBuf,
    compiled: String,
}

impl Case {
    fn args(&self, more: &[&str]) -> Vec<String> {
        let base = ["--framework", "dataform", "--dialect", "googlesql", "--engine", "bigquery", "--project", self.project.to_str().unwrap(), "--compiled", &self.compiled, "--target", "shop.mart.valid_orders"];
        base.iter().chain(more).map(|a| a.to_string()).collect()
    }

    fn run(&self, mode: &str, more: &[&str]) -> Outcome {
        std::env::set_var("FT_MOCK", mode);
        let o = translate(&self.args(more), &self.tools);
        std::env::remove_var("FT_MOCK");
        o
    }
}

fn failed(o: Outcome, part: &str) {
    match o {
        Outcome::Failed(m) if m.contains(part) => {}
        other => panic!("expected a failure of the processing with \"{}\": {:?}", part, other),
    }
}

fn unusable(o: Outcome, part: &str) {
    match o {
        Outcome::Input(m) if m.contains(part) => {}
        other => panic!("expected unusable input with \"{}\": {:?}", part, other),
    }
}

fn expected(table: &str, case: &str) -> String {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../analyzer/selftest").join(table)).unwrap();
    text.lines().find(|l| l.split('\t').next() == Some(case)).unwrap().split('\t').nth(2).unwrap().to_string()
}

fn checks() {
    let me = std::env::current_exe().unwrap();
    let work = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("translate-loop-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    let project = work.join("project");
    std::fs::create_dir_all(project.join("lib")).unwrap();
    // `translate` builds the modules that declare the schemas with `lake`, in a copy of the project: the
    // project is a real Lean project without any package (this test needs the Lean toolchain on PATH).
    let toolchain = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/lean-toolchain")).unwrap();
    std::fs::write(project.join("lean-toolchain"), toolchain).unwrap();
    std::fs::write(project.join("lakefile.toml"), "name = \"shop\"\ndefaultTargets = [\"Shop\"]\n\n[[lean_lib]]\nname = \"Shop\"\n").unwrap();
    std::fs::write(project.join("lake-manifest.json"), "{\"version\": \"1.3.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"name\": \"shop\", \"lakeDir\": \".lake\"}\n").unwrap();
    std::fs::write(project.join("Shop.lean"), "def Shop.nothing : Nat := 0\n").unwrap();
    let manifest = "[catalog]\nroots = [\"Shop\"]\nlib = \"lib\"\nsrc = \".\"\n";
    std::fs::write(project.join("flowtract.toml"), format!("{}schemas = \"Shop.schemas\"\n", manifest)).unwrap();
    let compiled = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/shop/artifacts/real/dataform/compile.json");
    let case = Case {
        tools: Tools { translator: me.clone(), generator: me.clone(), analyzer_bundle: None, print_last_input: false },
        project: project.clone(),
        compiled: compiled.to_str().unwrap().to_string(),
    };

    // --- without the analyzer: the command line is the translator's to judge, and its answer ends the run
    let typed = |args: &[&str]| translate(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>(), &case.tools);
    assert!(matches!(typed(&["--target"]), Outcome::Usage(_)), "not pairs: nothing to hand over");
    assert!(matches!(typed(&["target", "x"]), Outcome::Usage(_)));
    let Outcome::Final { code: 2, stdout: Some(text), stderr } = case.run("wrong-use", &[]) else { panic!("the answer of the translator is the outcome") };
    assert_eq!((text.as_str(), stderr.as_str()), ("", "wrong use\n"));
    failed(case.run("crash-at-once", &[]), "exit 7");
    println!("ok: the command line is judged by the translator");

    if flowtract_analyzer::Bundle::embedded().is_none() {
        failed(case.run("ok", &[]), "this build contains no analyzer bundle");
        println!("ok: a build without a bundle says so (exit code 5)");
        println!("SKIPPED: every check that runs the analyzer module — this build contains no analyzer bundle (FLOWTRACT_ANALYZER_BUNDLE was not set at build time)");
        let _ = std::fs::remove_dir_all(&work);
        return;
    }

    // --- the whole conversation: three requests, the texts verbatim; in the mode `ok` the stand-in knows no rounds
    let started = std::time::Instant::now();
    let Outcome::Final { code: 0, stdout: Some(text), stderr } = case.run("ok", &["--format", "lean"]) else { panic!("no final step") };
    println!("ok: one conversation (3 requests) took {} ms in this process", started.elapsed().as_millis());
    assert_eq!(stderr, "a note of the translator\n");
    assert!(text.ends_with("no line end after this"));
    let bundle = flowtract_analyzer::Bundle::embedded().unwrap();
    let line = |start: &str| text.lines().find(|l| l.starts_with(start)).unwrap_or_else(|| panic!("no line {}", start)).to_string();
    assert_eq!(line("schema="), "schema=flowtract-translate-input/2");
    assert_eq!((line("framework="), line("dialect="), line("engine=")), ("framework=dataform".into(), "dialect=googlesql".into(), "engine=bigquery".into()));
    assert_eq!((line("target="), line("format=")), ("target=shop.mart.valid_orders".into(), "format=lean".into()));
    assert_eq!(line("schemasSha256="), format!("schemasSha256={}", sha256_hex(SCHEMAS.as_bytes())));
    assert_eq!(line("schemas="), format!("schemas={}", SCHEMAS.trim()));
    assert_eq!(line("read="), "read=flowtract-read-input/2 1");
    assert_eq!(line("module="), format!("module={}", bundle.module_sha256()));
    assert_eq!(line("descriptor="), format!("descriptor={0} {0}", bundle.descriptor_sha256()));
    let identity = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../analyzer/selftest/expected-identity.txt")).unwrap().replace("\r\n", "\n");
    assert_eq!(line("identity="), format!("identity={}", sha256_hex(identity.as_bytes())));
    assert_eq!(line("abi="), "abi=2");
    let e = flowtract_cli::translate::ENGINE;
    assert_eq!(
        line("runtime="),
        format!(
            "runtime=wasmtime {} stack={} memory={} fuel={} fresh=Bool(true) code=precompiled-embedded nan=Bool(true) machine={} Arr([])",
            flowtract_analyzer::RUNTIME_VERSION,
            e.max_wasm_stack,
            e.memory_limit,
            e.fuel,
            std::env::consts::ARCH
        )
    );
    // the answers of the module, in the order asked, with the bytes of the self-test
    let responses: Vec<&str> = text.lines().filter(|l| l.starts_with("response ")).collect();
    assert_eq!(
        responses,
        vec![
            format!("response q1 status=0 payload={}", expected("expected-answers.tsv", "a01_select_columns")),
            format!("response q2 status=0 payload={}", expected("expected-table-names.tsv", "t01_join")),
            format!("response q3 status=2 payload={}", expected("expected-answers.tsv", "i04_garbage")),
        ]
    );
    // without --format the field is empty: the default is the translator's decision
    let Outcome::Final { stdout: Some(again), .. } = case.run("ok", &[]) else { panic!("no final step") };
    assert!(!again.is_empty());
    assert_eq!(again, text.replace("format=lean", "format="), "two runs agree");
    // a conversation without a translation, and one that breaks off: the rounds begin from nothing and give the same
    for mode in ["rounds", "broken"] {
        let Outcome::Final { code: 0, stdout: Some(text), .. } = case.run(mode, &[]) else { panic!("{}: no final step", mode) };
        assert_eq!(text, again, "{}", mode);
    }
    println!("ok: the conversation, the rounds after it, the document and the answers of the module");

    // --- the output directory: one file, under the name the translator gives
    let out = work.join("out").join("made-by-the-run");
    let to = |mode: &str, dir: &Path, more: &[&str]| case.run(mode, &[&["--out", dir.to_str().unwrap()], more].concat());
    let Outcome::Final { code: 0, stdout: Some(printed), .. } = to("ok", &out, &[]) else { panic!("not written") };
    let file = out.join("answer.txt");
    assert_eq!(printed, "", "with a file, the standard output is what the translator says");
    let content = std::fs::read_to_string(&file).unwrap();
    assert!(content.ends_with("no line end after this") && content.contains("response q3 "));
    std::fs::write(&file, "something else").unwrap();
    unusable(to("ok", &out, &[]), "--overwrite yes");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "something else");
    let Outcome::Final { code: 0, .. } = to("ok", &out, &["--overwrite", "yes"]) else { panic!("not replaced") };
    assert_eq!(std::fs::read_to_string(&file).unwrap(), content);
    assert_eq!(std::fs::read_dir(&out).unwrap().count(), 1, "nothing else is written");
    // never into the project directory itself or a place the invocation reads, however it is spelled
    let before = std::fs::read(&compiled).unwrap();
    std::fs::create_dir_all(project.join(".lake")).unwrap();
    for inside in [project.clone(), project.join("lib").join(".."), project.join("lib"), project.join("lib").join("deeper"), project.join(".lake").join("x"), compiled.clone()] {
        unusable(to("ok", &inside, &["--overwrite", "yes"]), "reads");
    }
    assert!(!project.join("answer.txt").exists() && !project.join("lib").join("answer.txt").exists() && !project.join("lib").join("deeper").exists() && !project.join(".lake").join("x").exists());
    assert_eq!(std::fs::read(&compiled).unwrap(), before);
    // any other directory inside the project is an output directory like another
    let inside = project.join("new").join("deeper");
    let Outcome::Final { code: 0, .. } = to("ok", &inside, &[]) else { panic!("not written inside the project") };
    assert_eq!(std::fs::read_to_string(inside.join("answer.txt")).unwrap(), content);
    std::fs::remove_dir_all(project.join("new")).unwrap();
    // the directory that holds the compiled file, when the file to write has the name of that input
    let beside = work.join("out").join("beside");
    std::fs::create_dir_all(&beside).unwrap();
    let named = beside.join("answer.txt");
    std::fs::copy(&compiled, &named).unwrap();
    let mut with_input = case.args(&["--out", beside.to_str().unwrap(), "--overwrite", "yes"]);
    let at = with_input.iter().position(|a| a == "--compiled").unwrap() + 1;
    with_input[at] = named.to_str().unwrap().to_string();
    std::env::set_var("FT_MOCK", "ok");
    unusable(translate(&with_input, &case.tools), "reads");
    std::env::remove_var("FT_MOCK");
    assert_eq!(std::fs::read(&named).unwrap(), before);
    #[cfg(unix)]
    {
        // a name that is a link is never followed: without --overwrite refused, with it the link is replaced
        let linked = work.join("out").join("linked");
        std::fs::create_dir_all(&linked).unwrap();
        let elsewhere = work.join("out").join("elsewhere.txt");
        std::fs::write(&elsewhere, "kept").unwrap();
        std::os::unix::fs::symlink(&elsewhere, linked.join("answer.txt")).unwrap();
        unusable(to("ok", &linked, &[]), "not a regular file");
        unusable(to("ok", &linked, &["--overwrite", "yes"]), "not a regular file");
        assert_eq!(std::fs::read_to_string(&elsewhere).unwrap(), "kept");
    }
    // a file is written only as the protocol allows
    let other = work.join("out").join("other");
    failed(to("file-and-exit4", &other, &[]), "does not allow");
    failed(to("file-outside", &other, &[]), "does not allow");
    failed(case.run("file-always", &[]), "does not allow");
    assert!(!other.exists() && !work.join("out").join("answer.txt").exists());
    println!("ok: the output directory");

    // --- the exit code is the translator's
    assert!(matches!(case.run("exit4", &[]), Outcome::Final { code: 4, .. }));
    assert!(matches!(case.run("exit2", &[]), Outcome::Final { code: 2, .. }));
    // --- everything else is a failure of the processing
    failed(case.run("garbage", &[]), "cannot be used");
    failed(case.run("other-schema", &[]), "schema");
    failed(case.run("crash", &[]), "exit 7");
    failed(case.run("same-id", &[]), "asked twice");
    failed(case.run("no-request", &[]), "without a request");
    failed(case.run("other-entry", &[]), "not an entry");
    failed(case.run("upper-case-hex", &[]), "lower-case hex");
    failed(case.run("exit1", &[]), "exit code 1");
    failed(case.run("no-end", &[]), "roundsLeft 3 after one with 3");
    failed(case.run("rising", &[]), "roundsLeft 1 after one with 0");
    failed(case.run("after-zero", &[]), "roundsLeft 0 after one with 0");
    failed(case.run("no-rounds-left", &[]), "without roundsLeft");
    failed(case.run("old-proceed", &[]), "no limit");
    // --- the limits of the run: a started program is stopped, and the end is the one the translator stated
    let clock = std::time::Instant::now();
    for mode in ["slow", "slow-model"] {
        match case.run(mode, &[]) {
            Outcome::Final { code: 5, stdout: Some(o), stderr } if o.is_empty() && stderr == "stopped by the time limit\n" => {}
            other => panic!("{}: {:?}", mode, other),
        }
    }
    assert!(clock.elapsed() < std::time::Duration::from_secs(20), "stopped at the deadline: {:?}", clock.elapsed());
    // a translator that never answers in the conversation: one that took the hand-over, and one that does not even read it
    let reached = work.join("reached");
    std::env::set_var("FT_MOCK_REACHED", &reached);
    for mode in ["silent", "deaf"] {
        let clock = std::time::Instant::now();
        match case.run(mode, &[]) {
            Outcome::Final { code: 5, stdout: Some(o), stderr } if o.is_empty() && stderr == "stopped by the time limit\n" => {}
            other => panic!("{}: {:?}", mode, other),
        }
        assert_eq!(std::fs::read_to_string(&reached).ok().as_deref(), Some(mode), "the conversation had begun before the deadline");
        assert!(clock.elapsed() < std::time::Duration::from_secs(SHORT + 5), "stopped at the deadline: {:?}", clock.elapsed());
        println!("ok: a translator that never answers ({}) is stopped at the time limit of {} s ({:?})", mode, SHORT, clock.elapsed());
    }
    std::env::remove_var("FT_MOCK_REACHED");
    let clock = std::time::Instant::now();
    let hungry = case.run("hungry", &[]);
    if cfg!(any(windows, target_os = "linux")) {
        // the end is one the translator stated for the memory limit: killed by this program at the limit, or
        // (Windows) the compiler of the small project reached these 256 megabytes first and its build failed
        match hungry {
            Outcome::Final { code: 5, stdout: Some(o), stderr } if o.is_empty() && (stderr == "stopped by the memory limit\n" || (cfg!(windows) && stderr == "a build reached the memory limit\n")) => {}
            other => panic!("hungry: {:?}", other),
        }
        println!("ok: a started program is stopped at the memory limit ({:?})", clock.elapsed());
    } else {
        // no memory limit on this system: the program takes twice the limit and ends on its own
        failed(hungry, "exit 9");
        println!("ok: on this system no memory limit is applied to started programs (the program took twice the limit and ended on its own)");
    }
    assert!(flowtract_cli::LIMITS_BOUNDARY.contains("there is no memory limit on any other system (macOS among them)"));
    assert!(flowtract_cli::LIMITS_BOUNDARY.contains("on Linux and macOS it may be left running"));
    let missing = Tools { translator: work.join("no-such-translator"), ..case.tools.clone() };
    std::env::set_var("FT_MOCK", "ok");
    failed(translate(&case.args(&[]), &missing), "could not be started");
    failed(translate(&case.args(&[]), &Tools { generator: work.join("no-such-generator"), ..case.tools.clone() }), "could not be started");
    failed(translate(&case.args(&[]), &Tools { analyzer_bundle: Some(work.join("no-such-bundle")), ..case.tools.clone() }), "analyzer bundle");
    std::env::remove_var("FT_MOCK");
    println!("ok: exit codes and protocol failures");

    // --- the project
    unusable(case.run("model-refuses", &[]), "refused the project");
    std::fs::write(project.join("flowtract.toml"), manifest).unwrap();
    unusable(case.run("ok", &[]), "schemas");
    std::fs::write(project.join("flowtract.toml"), format!("{}schemas = \"Shop.schemas\"\n", manifest)).unwrap();
    println!("ok: the project");

    // --- the executables: flowtract-dev with the stand-ins, flowtract without the Lean executables beside it
    let dev = |mode: &str, bundle: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_flowtract-dev"))
            .args(["translate", "--generator", me.to_str().unwrap(), "--translator", me.to_str().unwrap()])
            .args(bundle)
            .args(case.args(&[]))
            .env("FT_MOCK", mode)
            .output()
            .unwrap()
    };
    let run = dev("ok", &[]);
    assert_eq!((run.status.code(), String::from_utf8(run.stdout).unwrap(), String::from_utf8(run.stderr).unwrap()), (Some(0), again.clone(), "a note of the translator\n".to_string()));
    let run = dev("exit4", &[]);
    assert_eq!((run.status.code(), String::from_utf8(run.stdout).unwrap()), (Some(4), "{\"outcome\":\"unsupported\"}\n".to_string()));
    assert_eq!(dev("crash", &[]).status.code(), Some(5));
    // the bundle named at run time, for developers: the files of the build, if they are still where they were
    if let Some(dir) = std::env::var_os("FLOWTRACT_ANALYZER_BUNDLE").filter(|d| Path::new(d).join("flowtract_analyzer.wasm").is_file()) {
        let run = dev("ok", &["--analyzer-bundle", Path::new(&dir).to_str().unwrap()]);
        assert_eq!((run.status.code(), String::from_utf8(run.stdout).unwrap()), (Some(0), again.clone()));
        println!("ok: flowtract-dev translate --analyzer-bundle");
    } else {
        println!("SKIPPED: flowtract-dev translate --analyzer-bundle (FLOWTRACT_ANALYZER_BUNDLE does not name the bundle files at test time)");
    }
    let product = Command::new(env!("CARGO_BIN_EXE_flowtract")).arg("translate").args(case.args(&[])).env("FT_MOCK", "ok").output().unwrap();
    assert_eq!(product.status.code(), Some(5), "no Lean executable beside the product executable of the build directory");
    // build-record: both executables of one build print the same record; it names the machine code this build
    // embedded (the SHA-256 is computed by the executable from its own bytes), or `null` without a bundle
    let record = |exe: &str, args: &[&str]| {
        let run = Command::new(exe).arg("build-record").args(args).output().unwrap();
        (run.status.code(), String::from_utf8(run.stdout).unwrap())
    };
    let (code, printed) = record(env!("CARGO_BIN_EXE_flowtract"), &[]);
    assert_eq!(code, Some(0));
    assert_eq!(record(env!("CARGO_BIN_EXE_flowtract-dev"), &[]), (code, printed.clone()));
    assert!(printed.starts_with(&format!("{{\"schema\":\"{}\"", flowtract_cli::BUILD_RECORD_SCHEMA)), "{}", printed);
    match flowtract_analyzer::precompiled() {
        Some(built) => {
            assert!(printed.contains(&format!("\"sha256\":\"{}\",\"bytes\":{},\"target\":\"{}\"", built.code_sha256, built.code_bytes, built.target)), "{}", printed);
            assert!(printed.contains(&format!("\"moduleSha256\":\"{}\"", built.module_sha256)), "{}", printed);
            assert!(printed.contains("\"nanCanonicalization\":true,\"cpuFeatures\":[]"), "{}", printed);
        }
        None => assert!(printed.contains("\"analyzer\":null"), "{}", printed),
    }
    assert_eq!(record(env!("CARGO_BIN_EXE_flowtract"), &["--format", "json"]).0, Some(2), "build-record takes no option");
    println!("ok: build-record");
    println!("ok: the executables");
    let _ = std::fs::remove_dir_all(&work);
}

fn main() {
    if let Ok(mode) = std::env::var("FT_MOCK") {
        std::process::exit(stand_in(&mode));
    }
    checks();
    println!("translate_loop: all checks passed");
}
