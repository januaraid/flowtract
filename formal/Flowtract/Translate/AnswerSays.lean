import Flowtract.GoogleSql.Tree.Say.Anew
import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.AnswerSays — what is read of an answer is what the answer says

`Answers` says where a tree comes from: the answer of this run, decoded, was turned into the tree by the definitions of the reader. `answers_say` leads from there to
a sentence that does not name the rules of the reader: the decoded answer says the query (`Tree.AnswerSays`), in the official names of the resolved AST.

The parts of a tree that the answer does not say, such as the body beside a grouping, are the ones their definitions make of the parts it says (`Tree.Stmt.Written`). What is written anew
before the reading is said with its places (`Tree.AnewFrom`). So one answer says one query, and it is the one that is read (`Tree.answer_unique`, `Tree.answer_only`), once it is given which
columns of the tables have no value in the model. `Answers` does not say which these are, so `AnswerFor` does not either; the conversion uses those of the declarations (`understood_ok`).
-/

namespace Flowtract.Translate

open GoogleSql.Tree (AnswerSays)

/-- 意味: 今回の渡された答えの中に、文 `sql` を尋ねた要求への答えがあり、それを復号したものが、問い合わせ `q` を言うこと（`Tree.AnswerSays`）。読み取りの規則は、ここに出てこない。`vol` は、同じ引数に違う値を
返しうる関数。どの列を、値の意味を持たない列（`blind`）としたかは、この命題は述べない。 -/
def AnswerFor (vol : Option (GoogleSql.Tree.Fn → Bool)) (ds : Proto.Descriptors) (rs : List Response) (cs : List ContractDecl) (tables : List Schema.Table) (node sql : String) (q : GoogleSql.Tree.Stmt) : Prop :=
  ∃ r resp payload m blind, request ds tables cs node sql = .ok r ∧ rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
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
    {q : GoogleSql.Tree.Stmt} (h : Answers ds rs cs env tables node sql q) : AnswerFor env.varies ds rs cs tables node sql q := by
  obtain ⟨r, resp, payload, m, blind, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨r, resp, payload, m, blind, h1, h2, h3, h4, GoogleSql.Tree.stated_says h5⟩

end Flowtract.Translate
