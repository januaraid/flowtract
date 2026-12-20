import Flowtract.Traceability

/-! # Flowtract.Words.Quality — words for the quality check of the readings, and for the macros of dbt

Each entry is written after reading its definition in `formal/Flowtract/Reading/Quality.lean`
and `formal/Flowtract/Adapter/DbtMacros.lean`. -/

namespace Flowtract.Words
open Flowtract Flowtract.Reading.Quality

reading_noun vqInput : "品質検査の入力" note "カタログの宣言、レビューで宣言に出会う場所、原文のまま残すと宣言された名前、語彙の問題。" := Reading.Quality.Input
reading_phrase vqPlaces (x : Reading.Quality.Input) : "{x}のうち、レビューで宣言に出会う場所の一覧" := x.places
reading_phrase vqDecls (x : Reading.Quality.Input) : "{x}のうち、宣言の一覧" := x.decls
reading_noun vqPlace : "レビューの場所" note "要件と、その条件の位置。" := Reading.Quality.Place
reading_phrase vqPlaceDecl (p : Reading.Quality.Place) : "{p}にある宣言名" := p.declaration
reading_noun vqDecl : "検査から見た宣言" note "名前、種類、題名、読み下しの事実。" := Reading.Quality.Decl
reading_phrase vqDeclName (d : Reading.Quality.Decl) : "{d}が持つ宣言名" := d.name
reading_phrase vqDeclKind (d : Reading.Quality.Decl) : "{d}が持つ種類" := d.kind
reading_phrase vqDeclTitle (d : Reading.Quality.Decl) : "{d}が持つ題名" note "無ければ値なし。" := d.title
reading_phrase vqDeclReading (d : Reading.Quality.Decl) : "{d}の読み下しについて分かった事実" note "読み下しを作らない宣言では値なし。" := d.reading
reading_noun vqFacts : "読み下しの事実" note "1 つの宣言の読み下しについて、生成器が見つけたこと。" := ReadingFacts
reading_phrase vqExtent (r : ReadingFacts) : "{r}のうち、読み下せた範囲" note "full（すべて）、part（一部は原文）、none（示せない）のどれか。" := r.extent
reading_phrase vqBare (r : ReadingFacts) : "{r}のうち、言葉の無いまま残った Lean の名前の一覧" := r.bare
reading_phrase vqUnread (r : ReadingFacts) : "{r}のうち、原文で示した部分の一覧" note "場所、原文、理由の組。" := r.unread
reading_phrase vqWhy (r : ReadingFacts) : "{r}のうち、読み下しを示せない理由" := r.why
reading_phrase vqMade (r : ReadingFacts) : "{r}では、読み下しを作ることはできた" note "作ったが、元の命題に戻ることを確かめられなかった場合を含む。" := r.made = true
reading_noun vqFinding : "検査の結果の項目" note "どの宣言の、どの場所の、どの問題か。" := Finding
reading_phrase vqFindings (x : Reading.Quality.Input) : "{x}に対する検査の結果" := findings x
reading_phrase vqFindingDecl (f : Finding) : "{f}が挙げる宣言名" := f.declaration
reading_phrase vqFindingPlace (f : Finding) : "{f}が挙げるレビューの場所" note "場所が決まらないときは値なし。" := f.place
reading_phrase vqFindingIssue (f : Finding) : "{f}が挙げる問題" := f.issue
reading_phrase vqFindingClass (f : Finding) : "{f}が付ける分類" := f.cls
reading_noun vqIssue : "品質の問題" := Issue
reading_phrase vqIssuesOf (d : Reading.Quality.Decl) : "{d}について検査が見つける問題の一覧" := issuesOf d
reading_noun vqNoTitle : "題名が無いという問題" := Issue.noTitle
reading_noun vqNotFound : "命題の宣言が見つからないという問題" := Issue.notFound
reading_noun vqNoScene : "利用シーンが書かれていないという問題" := Issue.noScene
reading_noun vqCondition : "検査する条件" note "要件の条件 1 つと、その説明に利用シーンが書かれているか。" := Reading.Quality.Condition
reading_phrase vqConditions (x : Reading.Quality.Input) : "{x}のうち、条件の一覧" := x.conditions
reading_phrase vqConditionPlace (c : Reading.Quality.Condition) : "{c}が表すレビューの場所" := c.place
reading_phrase vqConditionNoScene (c : Reading.Quality.Condition) : "{c}には利用シーンが無い" := c.scene = false
reading_phrase vqBareName (n : String) : "名前{n}に言葉が無いという問題" := Issue.bareName n
reading_phrase vqUnnamed (n : String) : "変数{n}に人向けの名前が無いという問題" := Issue.unnamedVariable n
reading_phrase vqReadback (w : String) : "読み下しが元の命題に戻ることを確かめられないという問題（理由は{w}）" := Issue.readbackFailed w
reading_phrase vqNotRead (w : String) : "読み下しを作っていないという問題（理由は{w}）" := Issue.notRead w
reading_phrase vqFallback (p o w : String) : "場所{p}の部分を原文{o}で示したという問題（理由は{w}）" := Issue.fallback p o w
reading_noun vqClass : "問題の分類" note "未整備、意図して原文のまま、読み下しの失敗、表示データの不備、作者の確認待ちのどれか。" := Class
reading_noun vqMissing : "未整備という分類" := Class.missing
reading_noun vqFailure : "読み下しの失敗という分類" := Class.failure
reading_noun vqKept : "意図して原文のままという分類" := Class.kept
reading_phrase vqClassify (k : List (String × String)) (i : Issue) : "{i}の分類とその理由（原文のまま残すと宣言された名前は{k}）" := Reading.Quality.classify k i
reading_phrase vqMathLike (s : String) : "名前{s}は、短い数学の変数の形である" note "1 文字と、それに続く数字・プライムだけの名前。" := mathLike s = true

reading_phrase dbtForeignMacro (kv : String × Adapter.Json) : "{kv}は、組み込み以外のパッケージの、正しい形のマクロの要素である"
  note "キーがパッケージ名と名前から作った識別名で、組み込みのパッケージのものでなく、値に同じキーが 2 度現れない（作成時刻を除いた値が、それ自身と等しい）。" := Adapter.Dbt.ForeignMacro kv
reading_phrase dbtAddMacro (kv : String × Adapter.Json) (c : Adapter.Dbt.Compiled) : "{c}のマクロの一覧に{kv}を足したもの" := c.addMacro kv
reading_phrase dbtMacroFree (k : String) (c : Adapter.Dbt.Compiled) : "{c}のマニフェストにはマクロの一覧があり、識別名{k}はまだ使われていない"
  note "マニフェストが無いときは、何も求めない。" := c.MacroFree k
reading_names Flowtract.Adapter.Dbt.added_macro_only_warns : "kv" => "足すマクロ", "__src" => "足した後の読み取り結果", "__src#2" => "足す前の読み取り結果", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト"

reading_noun targetErrorWord : "対象の名前を断る理由" := Cli.TargetError
reading_phrase targetErrorUnknown (n : String) : "名前{n}は不明という理由" := Cli.TargetError.unknown n
reading_phrase targetErrorAmbiguous (n : String) (cs : List String) : "名前{n}はあいまいという理由（候補は{cs}）" := Cli.TargetError.ambiguous n cs
reading_phrase stringParts (s t : String) : "文字列{s}を{t}で区切った部分の一覧" := s.splitOn t
reading_names Flowtract.Translate.interruptedFinal_exit : "seen" => "上限の到達の種類"
reading_names Flowtract.Adapter.Dbt.added_macro_same_judgement : "kv" => "足すマクロ", "c" => "作成のコンパイル結果", "i" => "増分実行のコンパイル結果", "f" => "全件更新のコンパイル結果", "m" => "マニフェスト"
reading_names Flowtract.Reading.Quality.fallback_listed : "q" => "原文の部分", "d" => "その場所の宣言"
reading_names Flowtract.Reading.Quality.bareName_listed : "n" => "残った名前", "d" => "その場所の宣言"
reading_names Flowtract.Reading.Quality.kept_grounds : "kept" => "原文のままの名前の一覧", "n" => "名前", "r" => "その理由", "v" => "変数の名前"

end Flowtract.Words
