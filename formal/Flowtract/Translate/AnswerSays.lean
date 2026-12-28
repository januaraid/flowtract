import Flowtract.GoogleSql.Tree.Say.Stated
import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.AnswerSays — what is read of an answer is what the answer says

`Answers` says where a tree comes from: the answer of this run, decoded, was turned into the tree by the definitions of the reader. `answers_say` leads from there to
a sentence that does not name the rules of the reader: the decoded answer says the query (`Tree.AnswerSays`), in the official names of the resolved AST.

The parts of a tree that the answer does not say, such as the body beside a grouping, are the ones their definitions make of the parts it says (`Tree.Stmt.Written`). So one message says one
query (`Tree.says_unique`). **What is written anew before the reading is not determined by this sentence:** `Tree.Rewritten` allows it at the listed places and does not say where it has to be
done, and it is described by the functions that write it. So trust in the analyzer alone does not yet follow for an answer with such places.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (AnswerSays)

/-- 意味: 今回の渡された答えの中に、文 `sql` を尋ねた要求への答えがあり、それを復号したものが、問い合わせ `q` を言うこと（`Tree.AnswerSays`）。読み取りの規則は、ここに出てこない。`vol` は、同じ引数に違う値を
返しうる関数。 -/
def AnswerFor (vol : Option (GoogleSql.Tree.Fn → Bool)) (ds : Proto.Descriptors) (rs : List Response) (cs : List ContractDecl) (tables : List Schema.Table) (node sql : String) (q : GoogleSql.Tree.Stmt) : Prop :=
  ∃ r resp payload m, request ds tables cs node sql = .ok r ∧ rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧
    GoogleSql.Analyzer.Entry.analyze.decode ds payload = .ok m ∧ AnswerSays vol sql m q

/-- 題名: 渡された答えから読んだ問い合わせは、その答えが、公式の名前で言う問い合わせである

答えが問い合わせの答えであっても、テーブルを作る文の答えであっても成り立つ。読み取りが添える本体、集約の ORDER BY のキーの式、長さや桁の付いた CAST の内側の型は、答えの言う部分から
定義どおりに作られている（`Tree.Stmt.Written`）。**読む前に書き直す所（`Tree.Restated`）のある答えでは、問い合わせの意味は、これだけでは決まらない。** 比べない項目は `Tree.besideQuery` と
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
  exact ⟨r, resp, payload, m, h1, h2, h3, h4, GoogleSql.Tree.stated_says h5⟩

end Flowtract.Translate
