import Flowtract.GoogleSql.Tree.Say.Anew
import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.AnswerSays — what is read of an answer is what the answer says

`Answers` says where a tree comes from: the answer of this run, decoded, was turned into the tree by the definitions of the reader. `answers_say` leads from there to
a sentence in the official names of the resolved AST: the decoded answer says the query (`Tree.AnswerSays`).

The parts of a tree that the answer does not say, such as the body beside a grouping, are the ones their definitions make of the parts it says (`Tree.Stmt.Written`). What is written anew
before the reading is said with its places (`Tree.AnewFrom`). So one answer says one query, and it is the one that is read (`Tree.answer_unique`, `Tree.answer_only`), once it is given which
columns of the tables have no value in the model: the parameter `blind` of `AnswerFor`. `Answers` does not say which these are; `step_answers_say` does, for every node of one query of a delivered translation (`Asked`, which determines them: `Asked.unique`).
-/

namespace Flowtract.Translate

open GoogleSql.Tree (AnswerSays)

/-- 意味: 今回の渡された答えの中に、文 `sql` を尋ねた要求への答えがあり、それを復号したものが、問い合わせ `q` を言うこと（`Tree.AnswerSays`）。答えの言う部分は、公式の名前だけで述べる。答えの言わない部分は、読み取りの
定義（`Tree.Stmt.Written` の `withBody`・`castExpr`・`drawnArgs`・`readAggregate`・`groupingBody`・`readSetOp`・`readPivot`・`readAnalytic`・`readArray`・`Scan.again` と、その検査）がほかの部分から作るものであることを求めるので、答えの言う問い合わせが 1 つであることは、
この定義に対して言える。それらの意味を示した定理は `docs/reader-rewrites.md` の 2 章、信頼しているものは 3 章にある。`vol` は、同じ引数に違う値を
返しうる関数、`blind` は、値の意味を持たないものとして読む列。 -/
def AnswerFor (vol : Option (GoogleSql.Tree.Fn → Bool)) (blind : String → List Nat) (ds : Proto.Descriptors) (rs : List Response) (cs : List ContractDecl) (tables : List Schema.Table) (node sql : String) (q : GoogleSql.Tree.Stmt) : Prop :=
  ∃ r resp payload m, request ds tables cs node sql = .ok r ∧ rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
    GoogleSql.Analyzer.Entry.analyze.decode ds payload = .ok m ∧ AnswerSays vol blind sql m q

/-- 題名: 渡された答えから読んだ問い合わせは、その答えが、公式の名前で言う問い合わせである

答えが問い合わせの答えであっても、テーブルを作る文の答えであっても成り立つ。読み取りが添える本体、集約の ORDER BY のキーの式、長さや桁の付いた CAST の内側の型は、答えの言う部分から
定義どおりに作られている（`Tree.Stmt.Written`）。読む前に書き直す所は、`Tree.Anew` と `Tree.Hidden` が述べる。比べない項目は `Tree.besideQuery` と
`Tree.leftOut` にある。

変数:
* `ds` — メッセージの型の記述
* `rs` — 渡された答え
* `cs` — プロジェクトの契約
* `env` — 読み取りが木の外に尋ねること
* `tables` — 解析に知らせるテーブル
* `node` — ノードの名前
* `sql` — 解析した文
* `q` — 読んだ問い合わせ -/
theorem answers_say {ds : Proto.Descriptors} {rs : List Response} {cs : List ContractDecl} {env : GoogleSql.Tree.Env} {tables : List Schema.Table} {node sql : String}
    {q : GoogleSql.Tree.Stmt} (h : Answers ds rs cs env tables node sql q) : ∃ blind, AnswerFor env.varies blind ds rs cs tables node sql q := by
  obtain ⟨r, resp, payload, m, blind, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨blind, r, resp, payload, m, h1, h2, h3, h4, GoogleSql.Tree.stated_says h5⟩

/-- 題名: 渡された変換の、問い合わせだけを送るどのノードの木も、そのノードの文への答えが公式の名前で言う問い合わせから、定義どおりに作られている

値の意味を持たないものとして読む列も、解析に知らせる表も、今回の入力から 1 つに決まる（`Asked.unique`）。

変数:
* `sha`、`i` — 変換の段の引数
* `format`、`toFile` — 出力の形と、ファイルに書くか
* `d` — 渡された変換 -/
theorem step_answers_say {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ ds cs, Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧ ∀ n ∈ d.nodes, ∃ raw : Adapter.RawNode, raw.name = n.name ∧ (queryOnly raw = true →
      ∃ sql tables blind q, queryOf cs raw = .ok sql ∧ Asked sha i n.name tables blind ∧ AnswerFor (d.treeDecls cs).env.varies blind ds i.responses cs tables n.name (raw.wholeText sql) q ∧
        ((∃ snap, snap = true ∧ n.name = d.target ∧ (raw.kind.computed = true ∨ raw.kind = .operation)) ∨ ∃ s, n.source = stageOf false raw.kind (reading (movedBefore (d.trees.before n.name)) s (losing raw tables q)))) := by
  obtain ⟨rep, ds, cs, -, -, h3, h4, h5⟩ := node_facts h
  refine ⟨ds, cs, h3, h4, fun n hn => ?_⟩
  obtain ⟨raw, -, snap, s1, r2, -, -, -, -, sql, ts, r3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r10⟩ := h5 n hn
  refine ⟨raw, r2, fun hq => ?_⟩
  obtain ⟨blind, notes, a, ⟨r, m, q, b1, ⟨resp, p, c1, c2, c3⟩, b3, -, b5⟩, -⟩ := r10 hq
  refine ⟨sql, ts, blind, q, r3, a, ⟨r, resp, p, m, r2 ▸ b1, c1, c2, (request_entry b1).2 ▸ c3, GoogleSql.Tree.stated_says b3⟩, ?_⟩
  cases snap with
  | true => exact .inl ⟨true, rfl, (s1 rfl).1, (s1 rfl).2.1⟩
  | false => exact .inr (b5 rfl)

end Flowtract.Translate
