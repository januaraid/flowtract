import Flowtract.GoogleSql.Tree.Support
import Flowtract.Adapter.Read
import Flowtract.GoogleSql.Analyzer.Request

/-!
# Flowtract.Translate.Document — what every document of a translation has in common

The format and its fixed texts, the identification of what took part, and how a JSON value is written.
The document itself is `Delivered.toJson` (`Flowtract.Translate.Render`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json)

/-- 意味: 変換の答えの形式の名前。 -/
def outputFormat : String := "flowtract-translate-output/3"

/-- 意味: 変換の答えが、検証について述べること。決まった語 `none`: 検証は行っておらず、成立も
していない。 -/
def verificationState : String := "none"

/-- 意味: 解析器とのやりとり 1 回の識別。要求の識別名、入口、要求のバイト列の SHA-256、答えの
バイト列の SHA-256。`writes` は、スクリプトの文の答えなら、文が書くテーブルのそれぞれと、文の最初の行。人に見せるためだけに使う。 -/
structure Exchange where
  id : String
  entry : String
  requestSha256 : String
  responseSha256 : String
  writes : List (String × String) := []
  deriving DecidableEq, Repr

/-- 意味: 変換に使った解析器とランタイムの識別（シェルが報告し、固定した値と一致したもの）。
`moduleSha256` は、実行ファイルに埋め込まれた機械語のもとになった WebAssembly のモジュールの
SHA-256 で、実行ファイルのビルドが、コンパイルしたそのバイト列から計算して記録した値である
（モジュールそのものは実行ファイルに入っていないので、実行時に計算し直す値ではない）。`machine` は、
その機械語がどの計算機のために作られたか。 -/
structure Bundle where
  /-- SHA-256 of the WebAssembly module the embedded machine code was compiled from, as the
  build of the executable recorded it. -/
  moduleSha256 : String
  descriptorSha256 : String
  identity : String
  abiVersion : Nat
  runtime : GoogleSql.Analyzer.Runtime
  /-- For which architecture, and with which CPU features, the embedded machine code was
  compiled. Judged by `Translate.step`; not written into the answer, which is the same on
  every machine. -/
  machine : GoogleSql.Analyzer.Machine
  deriving DecidableEq, Repr

/-! ## Fixed texts -/

/-- **The first statement of every answer of a successful translation.** It begins with
the statement that the translation succeeded and that no verification was performed or
established.

意味: 成功した変換の答えの、最初の文。変換が成功したこと、検証は行っておらず成立もしていない
ことから始まる。`documented` は、プロジェクトが契約を述べず、文書から取った性質だけによる、呼び出しの形の数。 -/
def deliveredMessage (target : String) (nodes inputs contracts documented : Nat) : String :=
  "TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. The compiled SQL of " ++
    target ++ " and of its dependency closure (" ++ toString nodes ++
    " node(s), " ++ toString inputs ++
    " external input table(s), " ++ toString contracts ++ " external function(s) or model(s) under a contract" ++
    (if documented = 0 then "" else ", " ++ toString documented ++ " call shape(s) of VECTOR_SEARCH under properties taken from the BigQuery documentation") ++ ") was converted into the formal model. " ++
    "No proof goal was generated and no proof was checked. That the real tables have the declared schemas" ++
    (if contracts = 0 then "" else ", that the external processing satisfies its contracts") ++
    (if documented = 0 then "" else ", that VECTOR_SEARCH behaves as its documentation says") ++
    (if contracts = 0 ∧ documented = 0 then " is an outside premise" else ": these are outside premises") ++
    " (outsidePremises). Exit code 0 of translate is not a verification result."

/-- What rests on names and words where a run reads the metadata of BigQuery.

意味: `INFORMATION_SCHEMA` のビューと `__TABLES__` を入力とするときに、信頼していることの文。 -/
def metadataStatement : String :=
  "Views of INFORMATION_SCHEMA and __TABLES__ change while a run writes its tables. Flowtract knows them by their names (Flowtract.Schema.metadataName) and lets every statement that reads one find other rows, like every external input that several statements read (Flowtract.Translate.step_separate). Processing known by a contract only may read one too: that its contract holds for contents that everything it reads had together at one moment while it ran is among what is confirmed outside. Nothing is assumed of the rows beyond the declared columns and the stated assumptions, not even that a table just written is among them, so a counterexample may show rows that no real run leaves. Assumed, not proved: that one statement sees one state of such a view."

/-- What a translation rests on and cannot establish; stated in every answer. Each
statement says what is proved (with the name of the theorem) and what is trusted.

意味: 変換が拠って立ち、変換自身では確かめられないこと（信頼境界）。どの答えにも書く。各文は、
証明されていること（定理の名前つき）と、信頼していることを分けて述べる。組の左は、何を信頼しているかを言う題名で、文の報告が使う。題名が全文を言い尽くすことは、証明していない。 -/
def trustTitled : List (String × String) :=
  [ ("That Flowtract's own WebAssembly build of the GoogleSQL analyzer resolves a statement as BigQuery does, and that its answers arrive unchanged",
      "The analyzer is a WebAssembly module that the Flowtract project builds from the published GoogleSQL source (identity.analyzer); it is not a product or a guarantee of the authors of GoogleSQL. That it resolves a statement as BigQuery does is assumed, not proved. An answer is matched with its request by the identifier of the request only: the answer repeats neither the SQL text nor the catalog. What is checked of its content: the tables the converted statement reads are among the tables the other entry point of the analyzer listed for the node, and every column it uses was introduced where the statement can see it, with the same type. That the shell sent the bytes of each request and returned the bytes of the module's answer, the WebAssembly runtime and the operating system are trusted."),
    ("That the answer of the analyzer is written in the documented encoding, states the right places in the text, and gives constants the values BigQuery gives them",
      "The answer of the analyzer is decoded with the descriptor set of that build (Flowtract.Proto.decode) and read by rules that can be written back (Flowtract.GoogleSql.Tree.read). Proved: the bytes are an encoding of the decoded message, and two inputs decoded to the same message carry the same content (Flowtract.Proto.decode_faithful); an accepted answer is what the rules write back from the tree they read, up to fields that hold their default, places in the text and two marks that say only how something was written, preserve_in_literal_remover and field_expr_is_positional (Flowtract.GoogleSql.Tree.read_written, read_determines); every constant for which the answer states a place is written there in the text of the SQL in one of the permitted forms, and a constant without a place is accepted only if it is a NULL without the mark of a written type, or its type holds no date or time and either it has no such mark or the whole text of the SQL has a permitted form (read_constants); every call of a declared external function writes the declared name (read_names); every table is written, in every statement, with the name the answer gives it, letter case included (read_tables, item_tables). Trusted: that the answer states the right place of a name in the text, that the specification of the encoding is the protocol-buffer encoding, that the descriptor set describes the messages of the module, the table of defaults, that the two marks do not change the meaning of a statement, and that the value the analyzer gives to a permitted constant, one without a place included, is the value BigQuery gives to it."),
    ("That the meaning the specification gives to a resolved statement is the one it has in GoogleSQL and BigQuery",
      "The conversion of the resolved statements into the plans of the formal model keeps the meaning: what is established of the delivered closure, under the contracts of the project, holds of every run that the resolved statements of this call permit, on input tables with all their declared columns, and none of these runs fails (Flowtract.Translate.step_preserved). The meaning of the resolved statements is the one the specification gives to them (Flowtract.GoogleSql.Tree.Sem). That this meaning is the meaning of GoogleSQL and of BigQuery is assumed, not proved, and so is that a function name and signature number of the analyzer mean the function of the model they are read as."),
    ("That BigQuery can meet no other errors outside the result than the ones the specification lists",
      "Which errors may occur outside the result is part of that meaning. BigQuery may evaluate expressions on rows that a condition drops, and in other orders than the statement is written in. The errors this can cause are taken to be those the specification lists (Flowtract.GoogleSql.Core.Rel.Fault); the documentation of BigQuery does not say that there are no others, and this cannot be proved."),
    ("That BigQuery does not evaluate expressions on certain rows of joins, aggregates and empty inputs",
      "Assumed about such evaluations: where a join has the equation a.k = b.k, an expression over a.k is not evaluated with b.k on rows of b without a partner (not observed in a finite number of trials); an aggregate is not computed over the pairs of rows that the condition of their own join (ON, or WHERE over both tables) drops, nor over rows that are kept together with rows that are dropped, nor over rows outside the frame of a window function, nor over rows that DISTINCT, HAVING MAX or HAVING MIN inside the call leaves out (no document and no source that was read names a plan that does this, so the model has no such failure; that none was observed in a finite number of trials is an aid only; no page excludes it, so it is stated as an outside premise wherever a function that can fail stands over such rows); it may be computed early over the rows of one side of a join, each once, and over the rows two tables give together, by a condition written between them, before a further join drops some of them; a row that has a partner in an outer join is met without it, filled with NULL, only where a condition or an inner join can drop the partner first, above the join in the statement (the views it reads included) or inside the other side, and then by expressions only, not by an aggregate (not observed, under the same premise; a subquery for a value, EXISTS and LEFT JOIN UNNEST are treated alike); over an input without rows a constant expression such as DIV(1, 0) is not evaluated; an expression is not computed with a TRUE that EXISTS or IN has only before the condition or the comparison that decides it is applied (not observed); and a correlated subquery that uses the outer row in its SELECT list only does not fail with more than one row while the outer table is empty (not observed); a condition around a recursive query is applied to its finished rows and not inside it (concluded from the documentation, which says that the results of recursive CTEs are materialized); and a join written on the optional side of an outer join is made before the outer join (concluded from the order in which the documentation binds joins; another order would give another result)."),
    ("That the real external functions, models and services satisfy their contracts",
      "What an external function, model or service does is described by its contract (contracts), which the project declares. That the real processing satisfies its contract is an outside premise. A contract says nothing about processing it does not name, and what it leaves open is treated as possible, a different result for every call and a failure included."),
    ("That a program that makes a table (Python, own materialization, compiled at run time) satisfies the contract of that table",
      "A table that a program makes (a dbt model in Python or with a materialization of the project, a Dataform table compiled at run time) is not the result of a query in the artifact. Flowtract does not read the program: its rows are described by the external contract node:<table>, and the query that is analysed for the node is written by Flowtract from this contract and the declared dependencies (Flowtract.Translate.standIn). That it hands every row of the dependencies to the contract unchanged is checked in what was read and proved (Flowtract.Translate.step_hands). That the program satisfies the contract, reads nothing the contract does not allow for, writes no other table of the closure, and leaves a table with exactly the columns of the contract, is confirmed outside and listed with the node."),
    ("That BigQuery stores no NULL array, no array with a NULL element and no -0.0 in a table (a view can show them), and that no requirement needs 0.0 and -0.0 told apart",
      "A statement whose result holds an array with a NULL element fails, and a NULL array is stored as an empty array. These two rules rest on the documentation and on a finite number of observations. A table cannot hold a FLOAT64 -0.0: the documentation says so, and BigQuery was seen to store 0.0 and not to fail (CREATE TABLE AS SELECT, INSERT, UPDATE and MERGE; a finite number of observations). The model does the same with every row that a table node delivers, and takes no row of an external input or of an existing table to hold -0.0. A variable of a script keeps the sign of a zero in BigQuery (observed); therefore a variable that holds a FLOAT64 is refused. Three things have to be looked at by a person. First, a target that is a logical view: nothing is stored, and its rows are the values another statement reads from it, a NULL array and a -0.0 included. A query that returns the rows of the view directly shows a NULL array as an empty one, and fails for an array with a NULL element, which the model takes for a possible failure of every reading. Second, an external input that is a view: its zeros are taken to be 0.0, and that has to be confirmed. Third, a requirement, an assumption or a contract that tells 0.0 and -0.0 apart: they are different values in Lean and equal in SQL. Within a statement a computed zero keeps its sign, and no value that depends on the sign of a zero is settled (IEEE_DIVIDE by a zero, ATAN2 of two zeros, a zero written as text or JSON). An input with -0.0 is never confirmed as a counterexample."),
    ("That nine rules on which the documentation says nothing are what BigQuery does: rounding of AVG, rows without a partner used as values, the value shown for a group, arguments of SQL functions, their time zone, the rounding of elements of an array, what the subqueries of a statement that changes rows read, how often the array of UNNEST and the arguments of a function for each row are computed",
      "Nine rules of the model stand where the documentation of BigQuery says nothing. The mean of NUMERIC and BIGNUMERIC values is rounded half away from zero in the last digit (AVG; from the published source of GoogleSQL and a few observations). The name of a table on the optional side of an outer join, used as a value, is a STRUCT of NULLs and not NULL in a row without a partner (one observation). Where equal values of a group are not the same, as INTERVAL 30 DAY and INTERVAL 1 MONTH, the value shown is one of the values of the group (GROUP BY, DISTINCT; observations). A SQL function, temporary or one that stays after its script, computes each argument once for a call, so that a RAND() given to it has one value in the whole body (a finite number of observations, with RAND and GENERATE_UUID for temporary functions, also for one that another function calls, and with RAND for functions that stay). A SQL function, temporary or one that stays, that names no time zone uses the default time zone at its call, also where SET @@time_zone stands behind its definition (a few observations). The default_rounding_mode of a table is also the mode of numbers with a precision that are elements of an array, or stand inside its elements, where no rounding mode is written for them (a few observations; the documentation names columns and fields of a STRUCT). The subqueries of one statement that changes rows read its tables as they were before the statement (the documentation says it of the matching of a MERGE only; no statement can show it). The array of UNNEST is computed once for a row of the other item, not again for each element (the documentation says that it is computed for each row). In the same way a function that is called for each row of a table, such as ML.PREDICT, reads its arguments once for the row, not again for each row of its answer (concluded from what the documentation says of the output of ML.PREDICT)."),
    ("That BigQuery treats INTERVAL values finer than a microsecond as it was observed to: which calculations cut them, and which fail",
      "An INTERVAL has up to nine digits after the point of a second in the model. The documentation of BigQuery names six, for the written form, and says nothing about finer values. What the model does with them rests on a finite number of observations. The published source of GoogleSQL agrees with these rules: such values are read, stored, compared, summed and multiplied exactly; a CAST to STRING writes 6 or 9 digits where they are needed; / and AVG pass the rest of the months on as days (30 each) and the rest of the days as hours (24 each); EXTRACT cuts off what is smaller than its unit; a finer width of a bucket or of GENERATE_RANGE_ARRAY is an error. In two places the source has two modes, and which one BigQuery uses is documented nowhere. First, / and AVG: one mode cuts the result to whole microseconds toward zero, as BigQuery was seen to do, the other keeps the nanoseconds. The model permits both results. Second, a DATE, DATETIME or TIMESTAMP plus or minus an INTERVAL finer than a microsecond: one mode cuts the INTERVAL, the other adds it exactly, and BigQuery was seen to fail instead. The model has only this error. That is the safe side: an established verification shows that no such value reaches the operation, so it holds under either mode. The two choices together allow an error that neither mode of the source has and that BigQuery did not show: start_ts + (end_ts - start_ts) / 2 can fail in the model when the difference is an odd number of microseconds. Computed in whole microseconds, the middle has one value: TIMESTAMP_ADD(start_ts, INTERVAL DIV(TIMESTAMP_DIFF(end_ts, start_ts, MICROSECOND), 2) MICROSECOND). A counterexample that rests on one of these places, or on both together, is one of the model: the documentation does not guarantee the error, and a quotient or mean with nanoseconds was not observed."),
    ("That the framework sends the statements that were translated, which no compiled artifact holds",
      "Of a node that sends only its query, the query was translated. That the framework creates the table of such a node by replacing it with the result of that query, and a logical or materialized view with the query of its node, is the premise of the standard update statements (outsidePremises). Of a node that sends other statements beside its query, or updates its table, the statements were translated that Flowtract writes from the artifact as the framework would; that the framework sends exactly these, in this order and in these jobs, is part of the same premise. Of an operation of Dataform in the closure, its own statements were translated, and every table they create that is not temporary was looked at; what was not checked of it is listed with the node. The statements a framework really sends are in no compiled artifact."),
    ("That dbt adds the filter of a microbatch as Flowtract writes it; which batches ran is not known",
      "Of a dbt model with the strategy microbatch one batch was translated, for every time span of the length batch_size, aligned in UTC, that starts before 9999-01-01. The filter on event_time that dbt adds in every batch, and which batches a run has, are in no compiled artifact: Flowtract writes the filter as dbt 1.12 does, and that dbt adds exactly this is trusted. A result says nothing about which batches ran."),
    ("That BigQuery runs a reader of a logical view as one statement with the query of the view in its place",
      "Tables and logical views are different in the model (Flowtract.GoogleSql.Core.Node): a table holds the result of its query from the moment its node is run; a logical view holds its query, and a node that reads the view evaluates that query together with its own. What is said of a view target whose closure has only views is said of its evaluation on the inputs of any moment of reference; a view target over tables of the pipeline is evaluated once, after one run of the closure built them, and that it is read so is one of the outside premises. That BigQuery runs a reader of a view as one statement with the query of the view in its place is assumed."),
    ("That BigQuery answers a query on a materialized view with the rows of its query, as it documents",
      "A materialized view is read as the rows of its query on the present contents of the tables, and creating and refreshing it as one more computation of the query, whose errors are errors of the run. That BigQuery answers a query on a materialized view so - also where it combines stored rows with rows computed again, and where it answers another query of the closure from the view - is what its documentation states (materialized views without max_staleness are always fresh; that option changes no answer to a query that does not name the view), and is assumed, not proved. Storing turns a NULL array into an empty one and -0.0 into 0.0; in a column that is a FLOAT64 value or an array, each value read may be the stored or the computed one, and the goals ask for both. Refused, also as the target, are such values inside a STRUCT or an array. Inside a closure a materialized view is refused as well where it may answer with older rows, and where it uses the clock, a function of which only facts are known, or an external call."),
    ("That the framework and BigQuery create each table with the columns derived from its SQL",
      "The schema of the table of a node of the closure is not declared: it is derived from the node's own translation (the names and types of its output columns, in output order) and given to the analyzer for the statements of the later nodes. That the framework and BigQuery create the table with exactly these columns in this order is assumed, not proved."),
    ("That the shell hands the same answers to every step of a run, and that the statements of the closure run in the order of the dependencies",
      "Every delivered resolved statement is the reading of the answer handed over for its request (Flowtract.Translate.step_origin). The request was built from an SQL text, the tables that statement can read and the contracts of the project. For a node that sends only its query, the text is the compiled SQL of the node. For a node that sends other statements beside it or updates its table, the texts are those of its jobs, which Flowtract writes from the artifact as the framework would (Flowtract.Adapter.RawNode.jobs), and the tables include those that earlier statements made. The delivered closure is the conversion of exactly these statements (Flowtract.Translate.step_converts). These are statements about one call of the translation step; that the shell hands the same answers to every call of one run is trusted. That the framework and BigQuery run the statements of a closure in dependency order is assumed, not proved. Nodes without an order between them may run at the same time. That this gives no other contents and no other failure than running them one after another (Flowtract.Translate.step_parallel) rests on three assumptions about a statement: it reads the contents of the moment at which it starts, what it writes appears all at once when it ends, and its result depends only on the tables it reads. That theorem is about statements of any kind with these properties. That the statements of this closure, as they are converted, are such statements and compute what the formal model says of their nodes is not proved: an answer about a closure with nodes without an order between them rests on it."),
    ("That the parser of the analyzer states the right places at which a script is cut",
      "Where a node sends a script, Flowtract cuts its text at the places that the parser of the analyzer states. Proved: nothing is left out between the statements and conditions but white space, comments, semicolons and the words BEGIN, END, IF, THEN, ELSE, CASE, EXCEPTION, WHEN, ERROR, LOOP, WHILE, DO, REPEAT, FOR (Flowtract.GoogleSql.Tree.items_cover; the rounds of a loop behind the first one have no text of their own); a script with IF, CASE, RAISE or a handler that ends with RAISE is written as a list of statements that can end in every state the script can end in, and can fail where the script can (Flowtract.GoogleSql.Tree.Control.flat_permits); a statement written for a condition, for RAISE or for INTO is refused unless it was read in the form it was written in, and in this form it permits what it stands for (Flowtract.GoogleSql.Tree.item_aimed, Flowtract.GoogleSql.Tree.Aim.permits, Flowtract.GoogleSql.Tree.item_into, Flowtract.GoogleSql.Tree.held_permits), and the list of these statements, as they were read, permits what the script with its branches permits (Flowtract.GoogleSql.Tree.written_permits; for the list made from the text, a check that every run computes shows that it is such a list, and a script that does not pass is refused: Flowtract.Translate.step_branches. Compared is the script with its loops written out, its calls and computed texts replaced by what they run, and the checks that Flowtract adds for declared keys in it. That the queries these statements are rewritten into, too, permit every table that a run along the branches leaves is proved where none of these queries can fail, which the proof of normal execution shows, and where the rows of the input tables, of the tables that are there before the run and of those that statements around a query write fit their declared columns: Flowtract.Translate.step_branches_run. That theorem, and the one that begins with the statements as they are written (Flowtract.Translate.step_said_run), speak also of runs in which somebody writes an input table that the script only reads, between two of its statements. They suppose that nobody else changes the other tables that statements around a query write while these statements run, and, that every answer of outside processing has the declared number of columns, and that no table has a name that Flowtract gives to a variable; the second one supposes that inputs do not change where the script has a statement that Flowtract reads as several queries (an UPDATE or a MERGE that computes values for rows it drops), and that all statements are sent as one job (the warning several_jobs names the nodes where they need not be). It holds with every logical view of an earlier node evaluated when the script reads it (Flowtract.Translate.step_live_run); a node that writes a table such a view reads is refused. Assumed there, too, and stated on no page of BigQuery: a statement that runs later is not given an earlier time. About a run along the branches that comes to a statement without any result nothing is said. It is proved, too, where Flowtract adds statements because rows of a table the script reads or makes can expire. Not proved is a node whose script can work on a copy of a table (one that others write too), or that depends on a table with an expiration of whose content Flowtract does not know the form; the answer names it (the warning works_on_copy). The run that is followed takes the inputs at the moment of each statement; rows that the script itself wrote may expire between two statements of it, for a node that keeps its table between runs only rows of that table. Rows may expire between a condition and the statements behind it, too, and the script as it is written may lose the same rows (Flowtract.Translate.Overdue says which: rows of such a table that are past their age). Of a table that the script only reads, an input or one an earlier node made, any row past its age can be missing at every statement and every condition for itself; rows of the table of the node from before the script may go like those the script wrote. For a node named by works_on_copy the script as it is written is followed only where no row expires meanwhile. The list of the statements as they were read, where a branch is a condition on each of its statements, is followed in every case: what a run of the list leaves in which rows expire at the moments the model knows and others write such a table, the queries permit (Flowtract.Translate.step_meanwhile).); every round of a FOR gives the variable the row that the query of the FOR has at this place (Flowtract.GoogleSql.Tree.for_round); behind a ROLLBACK TRANSACTION, in a run that succeeds, every table is as it was at BEGIN, except those that Flowtract adds itself for the values of variables and for the rows it keeps from BEGIN on (Flowtract.Translate.WrittenItems.rollback); a loop is written out for a number of rounds computed from the script, with its condition asked in every round, and if the statements written so cannot fail and come to no statement without any result, then no loop goes on for longer, the script cannot fail, and the statements can end in every state the script can end in (Flowtract.GoogleSql.Tree.Control.loops_ok); and the statements, run one after the other, can leave exactly the rows in the table of the node that the resolved queries they are rewritten into can give, and can fail exactly when one of these queries can (Flowtract.GoogleSql.Tree.script_nodes; for the tables that an operation leaves, Flowtract.GoogleSql.Tree.script_tables); these queries are converted like every other query. That theorem does not say which error occurs, nor what a script that stopped leaves in the tables. For a delivered translation as a whole the same is proved of all its nodes together, provided that the input tables and the tables that are there before the run have the declared and the expected columns (Flowtract.Translate.step_statements). Each statement is given to the analyzer by itself; DECLARE and SET are given to it as a query with a CAST to the type of the variable, a condition as an ASSERT or as the value of a variable, a statement that is run on some paths only as it is written, its condition being put into what was read (a variable declared with a value there is NULL first; one declared already is only set; proved is, of the statement whose variables were replaced, that it permits exactly what it permits by itself where the condition is met, and that where it is not met no part of it is computed, a subquery in it included, so that it cannot fail and the tables and variables keep their content: Flowtract.GoogleSql.Tree.gated_open, Flowtract.GoogleSql.Tree.gated_shut), RAISE as an ASSERT that fails, the variable of a FOR as a query that gives a STRUCT of the constants of its row, and a call of a function that the script, or an operation before it, defines in SQL is replaced by its body. An EXECUTE IMMEDIATE whose text Flowtract can compute from the script is given to it as an ASSERT that the text is the computed one, the values of USING as variables, and that text; a CALL of a procedure that the script itself makes as declarations of the parameters, the statements of the body and assignments to the OUT and INOUT arguments; BEGIN and COMMIT TRANSACTION as nothing, and ROLLBACK TRANSACTION as statements that put back the rows which every table named as a target since BEGIN had then. That the computed text is right is no ground of an established verification, but one of a counterexample, and of a postcondition that is proved while normal execution is not. A CALL or an EXECUTE IMMEDIATE that only contracts of the project describe is given to it as writes of what the contracts declare: that they declare every effect is an outside premise, which nothing here checks; without such a contract the statement is refused. Trusted: that this keeps the meaning (of tables put in the place of variables, and of bodies in the place of calls, it is proved that the statements permit what the script permits, or can fail, or can come to a query added by the rewriting for which no result is permitted: Flowtract.Translate.Jobs.reads), that a function uses the default time zone in force at its call (observed in a few calls, not documented), and that a call or a cast that names no time zone means the one with this zone written in (documentation of @@time_zone, page System variables; the entries of FORMAT_TIMESTAMP, STRING, EXTRACT, CURRENT_DATETIME and CURRENT_TIME say nothing of a call without a zone, and that the origin TIMESTAMP_BUCKET takes if none is given, 1950-01-01 00:00:00, is a time in this zone was observed), that the table of the functions that use the default time zone says what the documentation says (Flowtract.GoogleSql.Tree.zoneTable; that the lists by which the zone is written in agree with it is proved, Flowtract.GoogleSql.Tree.callDepends_documented; that the body put in the place of a call, with new column numbers and this zone written in, then has the outcomes of the function on the values of the arguments is proved for every call that the rules of this specification replace, Flowtract.Translate.step_calls_mean, not for the functions the analyzer expands, those with an argument of ANY TYPE or a query in the body; the body meant is the one whose TIMESTAMP constants were turned back into calls, a step outside this theorem; if TIMESTAMP_BUCKET stands in the body without an origin, that the body put there has no outcome beside those of the function is proved only for a zone in which that origin can be computed, which every zone written by its name in SET @@time_zone is, Flowtract.Translate.named_origin_holds; that the calls inside the body were replaced without losing a result it permits is checked where the function is made, Flowtract.GoogleSql.Tree.item_inner), that these places are the ends of the statements and their kinds and the structure of the script, with the statements a loop repeats, are right, that the computed number of rounds is right, on which an established verification does not rest, but a counterexample of a script with such a loop does, and so does a postcondition that is proved while normal execution is not, that FOR takes the rows in the order that the ORDER BY of its query gives them, that the table kept for the INTO of several variables holds the rows of its query, that BigQuery divides the text in the same way, that the framework sends these texts, and that each statement changes the tables of BigQuery as the specification says (Flowtract.GoogleSql.Tree.Script.Ev)."),
    ("That the declared keys hold where a statement reads the tables is proved as far as is stated here; that BigQuery gives no other result where it relies on a key after rows have expired is open",
      "Flowtract checks the declared keys as part of normal execution, because BigQuery may rely on them. Proved for the statements as they were read: from the first check to the last statement the keys hold, or the run does not come so far (Flowtract.Translate.step_keys_hold, which also names the keys it does not count). The same is proved for the runs in which rows expire at any moment, where no run is permitted to fail, every row that a check reads has values in the columns known there, and the script does not itself write the table the foreign key refers to: the key then holds with regard to the rows the check found, also after some have gone (Flowtract.Translate.step_keys_meanwhile). A statement can rely on a key of a table that the pipeline writes only where the key was checked: in a node that writes the table of the key, by the checks after its statements, if it does not itself write a table referred to whose rows expire; elsewhere by the node before its first statement (the check then stands at the head of what is delivered for the node, whatever kind of node it is: Flowtract.Translate.step_keys_asked), or by the last node that writes the table of the key, at its end, if no later node writes the table referred to. A foreign key of that node's table is not checked in a run that does not declare it again after the table it refers to was made anew: it is taken to have ended, which is listed for confirmation. Where it is not so, and the key can be there, the translation is refused (Flowtract.Translate.step_keys_read). That these two hypotheses follow from an established verification is not proved yet. Not proved, and not taken for granted either: that a result for which BigQuery relies on the key after rows have gone, and takes such a row to be there still, is one the formal model permits. The model lets every reading find such a row or miss it, so it permits the result over the rows the check found; that relying on the key gives no other result is open work. A foreign key between two tables that no SQL of the pipeline writes, whose rows expire, is a matter of outside data and is listed among the outside premises."),
    ("That the functions of BigQuery have the values and the properties the specification states of them",
      "For many built-in functions the specification does not give the value for every argument, but only facts (Flowtract.GoogleSql.Core.Entry): for example UPPER of a text that is not ASCII, a regular expression, a hash. The facts are the types, the value or the error for some arguments, whether NULL gives NULL, whether the function can fail or give NULL, and a property of the result. A function that is no aggregate also gives the same value for the same arguments within one node of a run, and in every node if its result rests on its arguments alone (Flowtract.GoogleSql.Core.BuiltinFn.lasting); " ++ GoogleSql.Core.Rest.differs ++ "; an aggregate function of this kind (an approximate one, a sum of FLOAT64) may give another value at every evaluation. What is proved holds for every function that has these facts (Flowtract.GoogleSql.Core.Fns, Flowtract.GoogleSql.Core.OpenAgg). Where GROUP BY, DISTINCT or PIVOT puts values into one group that are equal and not the same (the FLOAT64 values 0.0 and -0.0, the INTERVAL values of 1 month and of 30 days), the model shows any one of the values of the group. That BigQuery shows one of them, and no other value equal to them, is not in the documentation; it rests on a finite number of observations. That the functions of BigQuery have them, and that the functions with a complete meaning give the values of the specification, was taken from the documentation. It is assumed, not proved, and a proof can rest on it. That a function does not fail beyond the cases the specification names is trusted on reasonable grounds, recorded per function (Flowtract.GoogleSql.Core.Fn.grounds, Flowtract.GoogleSql.Core.AggFn.grounds, Flowtract.GoogleSql.Core.PosFn.grounds): a page of the documentation that names cases of failure or says there is none, the published source of GoogleSQL, or a result seen from BigQuery. None of these is a proof: a page need not name every case, and BigQuery need not agree with the published source. A function without a ground may fail for all arguments. That a function gives NULL for a NULL argument, and that it gives no NULL otherwise, is recorded in the same way (Flowtract.GoogleSql.Core.BuiltinFn.strictGrounds, Flowtract.GoogleSql.Core.BuiltinFn.nonNullGrounds) and is claimed of no function without a ground."),
    ("That the machine code of the analyzer in this program is the correct compilation of its module",
      "The analyzer module is not compiled when this program starts. Its machine code was compiled from the module when the executable of Flowtract was built, by the compiler of the WebAssembly runtime, for the base instruction set of the architecture of the executable without any optional CPU feature, and is embedded in the executable (identity.analyzer.runtime.machineCode); the program loads only that embedded code, keeps no cache of compiled code and takes compiled code from no file, option, environment variable or network. The product is built without a WebAssembly compiler; that is a property of the build, looked at by a search of the executables for the names of the compiler, not proved and not checked at run time. Trusted, not proved and not checked at run time: that the embedded machine code is the correct compilation of the module (the compiler ran at build time, and its output is native code the program trusts as it trusts its own); that the SHA-256 reported for the module (identity.analyzer.moduleSha256) is the one of the bytes that were compiled (the build computes it from the bytes it compiles; the module itself is not in the executable and is not hashed at run time); that what the compiler recorded in the code about its own settings is true of the instructions; and the build that produced the executable. Checked by the runtime when the code is loaded: that the code records the same major version of the runtime (the runtime compares the major version only: that the compiler and the runtime that loads the code are the same exact release rests on the exact version requirements, the lock file and the build script of the build, not on a check at run time), the architecture and operating system of this program, and the fuel accounting, the WebAssembly features and the memory layout of the engine that runs it; and that the code is recorded as using no optional CPU feature the runtime asks the processor about (the runtime would accept the AArch64 settings sign_return_address, sign_return_address_all, sign_return_address_with_bkey and use_bti without asking). Checked by the program itself before it hands the code to the runtime, and by the build, from the record the compiler wrote into the code: that NaN canonicalization is recorded as on (the runtime does not compare that setting) and that every setting of the architecture, the four named ones included, is recorded as off; what the program reports about NaN canonicalization and CPU features to this translation step is read from that record, not from a constant. Code that fails one of these checks is not run. Not checked at run time: the bytes of the machine code themselves. Their SHA-256 is in no answer of this command, because it differs by target; the operation build-record of the executable prints it, computed from the bytes in the executable, and no expected value per target is pinned. That the answers of the analyzer do not depend on the architecture, on the operating system or on the settings of the compiler is not proved."),
    ("That lake and the Lean compiler compile the declared schemas and contracts correctly, and that packages at a fixed revision are as they are found",
      "The declared schemas of the external input tables (identity.schemasSha256) and the parts of the contracts that are data (identity.contractsSha256) are read, without evaluating code of the project, from Lean modules that Flowtract had lake compile in this run: from a copy of the sources of the project and of the packages it names by a local path, taken when the run began and read a second time for comparison, in a build area of its own inside the project (.flowtract); nothing that the user or an earlier run compiled of them is used. The packages the project requires at a fixed revision are used as lake finds them, and so is the formal package of Flowtract, which, when the project names it by a local path, must consist of the compiled modules the tool was built with. Compiling runs lake, the Lean compiler and code of the project (its lakefile, and macros, elaborators and commands of its source files) with the rights of the caller, without a sandbox. Trusted, not proved: lake and the Lean compiler, that is, that the compiled modules are the compilation of the copied sources; the copying and its comparison; the packages at a fixed revision as they are found; the loading of the compiled modules and the reading of the declaration from them. The translation step itself is handed the schemas and the contracts as documents and recomputes their digests; it does not see how they were obtained. That the declarations of the external input tables and the data read of a contract are those of the constants is confirmed by the Lean kernel in a verification (for the contracts the closure uses), not here."),
    ("That GoogleSQL has no way to read INFORMATION_SCHEMA or __TABLES__ that Flowtract does not see, and that one statement sees one state of them",
      metadataStatement) ]

/-- 意味: 変換の信頼境界の文の全文。 -/
def trustStatements : List String := trustTitled.map (·.2)

-- a rule that no page states as it stands is told to users in the words of `Inferred.text`
#guard Inferred.all.all fun t => trustStatements.any fun s => (s.splitOn t.text).length > 1

/-- 意味: `sqlValidityStatement` が、外部で確認するよう求めること。 -/
def sqlValidityAsks : List Ask :=
  [
    { en := "BigQuery, in the environment in which the pipeline runs, accepts the compiled SQL of every node of the closure: it parses and is analysed without error there."
      ja := "パイプラインが実行される BigQuery 環境は、依存閉包のすべてのノードのコンパイルされた SQL を受け付ける。つまり、そこでエラーなく構文解析され、意味解析される。"
      more := "Flowtract ran nothing on BigQuery; that the analyzer module accepted the SQL is not that confirmation. Errors that depend on the input data are not part of this premise: they are part of the formal model."
      moreJa := "Flowtract は BigQuery で何も実行していない。解析器のモジュールが SQL を受け入れたことは、その確認ではない。入力データに依存するエラーはこの前提の一部ではない。それらは形式モデルの一部である。" } ]

/-- **The outside premise that the compiled SQL can be run**: that the compiled SQL of the
closure is valid in the BigQuery environment in which the pipeline runs (syntax and
analysis) is confirmed outside. Stated in every answer of a translation and in every
verification report.

意味: コンパイル済み SQL が、パイプラインを実行する BigQuery の環境で（構文上・意味解析上）有効で
あることは、外部で確認する前提である、という文。変換のどの答えにも、検証のどの報告にも書く。 -/
def sqlValidityStatement : String := Ask.full sqlValidityAsks

/-! ## JSON -/

/-- 意味: 文字列を、JSON の文字列として書いたもの（`Json.quote`）。 -/
def quote (s : String) : String := Json.quote s

mutual
/-- 意味: JSON の値を、1 行の文字として書いたもの。オブジェクトの項目は与えられた順。 -/
def renderJson : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num t => t
  | .str s => quote s
  | .arr xs => "[" ++ renderItems xs ++ "]"
  | .obj fs => "{" ++ renderFields fs ++ "}"
def renderItems : List Json → String
  | [] => ""
  | [x] => renderJson x
  | x :: y :: xs => renderJson x ++ "," ++ renderItems (y :: xs)
def renderFields : List (String × Json) → String
  | [] => ""
  | [(k, v)] => quote k ++ ":" ++ renderJson v
  | (k, v) :: y :: xs => quote k ++ ":" ++ renderJson v ++ "," ++ renderFields (y :: xs)
end

/-! The same text with an accumulator: what is run. Written as above, every element copies the text
of all that follow it, which takes the time of the square of the length for a long document. -/

mutual
def renderTo (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ if b then "true" else "false"
  | .num t => acc ++ t
  | .str s => acc ++ quote s
  | .arr xs => renderItemsTo (acc ++ "[") xs ++ "]"
  | .obj fs => renderFieldsTo (acc ++ "{") fs ++ "}"
def renderItemsTo (acc : String) : List Json → String
  | [] => acc
  | [x] => renderTo acc x
  | x :: y :: xs => renderItemsTo (renderTo acc x ++ ",") (y :: xs)
def renderFieldsTo (acc : String) : List (String × Json) → String
  | [] => acc
  | [(k, v)] => renderTo (acc ++ quote k ++ ":") v
  | (k, v) :: y :: xs => renderFieldsTo (renderTo (acc ++ quote k ++ ":") v ++ ",") (y :: xs)
end

mutual
theorem renderTo_eq (acc : String) : ∀ j : Json, renderTo acc j = acc ++ renderJson j
  | .null => by simp [renderTo, renderJson]
  | .bool b => by simp [renderTo, renderJson]
  | .num t => by simp [renderTo, renderJson]
  | .str s => by simp [renderTo, renderJson]
  | .arr xs => by simp [renderTo, renderJson, renderItemsTo_eq _ xs, String.append_assoc]
  | .obj fs => by simp [renderTo, renderJson, renderFieldsTo_eq _ fs, String.append_assoc]
theorem renderItemsTo_eq (acc : String) : ∀ xs : List Json, renderItemsTo acc xs = acc ++ renderItems xs
  | [] => by simp [renderItemsTo, renderItems]
  | [x] => by simp [renderItemsTo, renderItems, renderTo_eq acc x]
  | x :: y :: xs => by
    simp [renderItemsTo, renderItems, renderTo_eq acc x, renderItemsTo_eq _ (y :: xs), String.append_assoc]
theorem renderFieldsTo_eq (acc : String) :
    ∀ fs : List (String × Json), renderFieldsTo acc fs = acc ++ renderFields fs
  | [] => by simp [renderFieldsTo, renderFields]
  | [(k, v)] => by simp [renderFieldsTo, renderFields, renderTo_eq _ v, String.append_assoc]
  | (k, v) :: y :: xs => by
    simp [renderFieldsTo, renderFields, renderTo_eq _ v, renderFieldsTo_eq _ (y :: xs), String.append_assoc]
end

def renderFast (j : Json) : String := renderTo "" j

/-- 題名: 実行される高速な JSON の書き出しは、定義どおりの書き出しと等しい -/
@[csimp] theorem renderJson_eq_fast : @renderJson = @renderFast := by
  funext j; simp [renderFast, renderTo_eq]

def strs (xs : List String) : Json := .arr (xs.map Json.str)

def nat (n : Nat) : Json := .num (toString n)

/-- 意味: 前提が当たるノードの名前を書く項目 `tables`。閉包の全体についての前提では、無い。 -/
def nodesMember (ns : List String) : List (String × Json) := if ns.isEmpty then [] else [("tables", .arr (ns.map .str))]

/-- 意味: 読み取りの警告を JSON の値にしたもの。`inClosure` は、対象の依存閉包にあるかどうかが分かっている警告にだけある。 -/
def warningJson (w : Adapter.Warning) : Json :=
  .obj ([("code", .str w.code), ("subject", .str w.subject), ("confirm", .str w.confirm)] ++ (w.inClosure.map fun c => ("inClosure", Json.bool c)).toList)

/-- The table of the supported functions with their signatures, as a document member. -/
def functionsJson (fs : List GoogleSql.Tree.SupportedFunction) : Json :=
  .obj [("note", .str GoogleSql.Tree.supportTableText),
    ("table", .arr (fs.map fun f => .obj [("function", .str f.word), ("signatures", strs (f.signatures.map (·.text)))]))]

/-- **The table for the reference of the catalog**: the same signatures as `functionsJson`, grouped by function and use.

意味: カタログの用語集に載せる、対応している関数の表。`functionsJson` と同じシグネチャを、関数と使い方ごとにまとめる。 -/
def supportedFunctionsJson (fs : List GoogleSql.Tree.SupportedFunction) : Json :=
  .obj [("note", .str GoogleSql.Tree.supportTableTextJa),
    ("table", .arr (fs.flatMap fun f => (f.signatures.map (·.use)).eraseDups.map fun u => .obj [("name", .str f.word),
      ("use", .str (u.text f.name)), ("useJa", .str (u.words f.name)),
      ("signatures", .arr ((f.signatures.filter (·.use = u)).map fun s =>
        .obj [("arguments", strs (s.written.map (·.text))), ("result", .str s.result.text)]))]))]

def runtimeJson (r : GoogleSql.Analyzer.Runtime) : Json :=
  .obj [("name", .str r.name), ("version", .str r.version), ("maxWasmStack", nat r.maxWasmStack),
    ("memoryLimit", nat r.memoryLimit), ("fuel", nat r.fuel),
    ("freshInstancePerCall", .bool r.freshInstancePerCall), ("machineCode", .str r.machineCode),
    ("nanCanonicalization", .bool r.nanCanonicalization)]

def settingsJson (s : GoogleSql.Analyzer.Settings) : Json :=
  .obj [("productMode", .str s.productMode), ("statementKinds", strs s.statementKinds),
    ("reservedKeywords", strs s.reservedKeywords),
    ("defaultTimeZone", .str s.defaultTimeZone), ("errorMessageMode", .str s.errorMessageMode),
    ("pruneUnusedColumns", .bool s.pruneUnusedColumns),
    ("preserveColumnAliases", .bool s.preserveColumnAliases),
    ("languageFeatures", strs s.features)]

end Flowtract.Translate
