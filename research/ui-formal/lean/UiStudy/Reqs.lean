import UiStudy.Props

/-!
# The requirements of the page

Each names, in words, what a user is given and the theorems that state it. A theorem that is gone does not compile here.
That an entry itself is gone no proof can say: `tools/Claims.lean` prints the entries and their statements, and the
printed list is compared with the kept one (`claims.txt`).
-/

namespace UiStudy

structure Req where
  id : String
  text : String
  theorems : List Lean.Name

def requirements : List Req :=
  [{ id := "SIDE-1", text := "広い画面では、利用者は一覧の幅を、180〜640 px のどの幅にも、マウスでもキーでも変えられる"
     theorems := [``resize_available, ``resize_by_key] },
   { id := "SIDE-2", text := "幅を変えても、表示している内容と選択は変わらない", theorems := [``resize_keeps] },
   { id := "SIDE-3", text := "変えた幅は、ページの移動・再表示の後も保たれ、範囲を外れない"
     theorems := [``width_kept, ``width_restored, ``width_bounds] },
   { id := "SIDE-4", text := "狭い画面では、一覧は一つの操作で開く", theorems := [``drawer_available] },
   { id := "SIDE-5", text := "広い画面では、どの要件のページへも一覧から一つの操作で移れる", theorems := [``requirement_reachable] },
   { id := "TREE-1", text := "ツリーを、選んだ段まで一つの操作で開ける", theorems := [``level_available, ``openTo_iff] },
   { id := "TREE-2", text := "節を一つ開閉しても、ほかの節は変わらない", theorems := [``toggle_other, ``toggle_self] },
   { id := "TREE-3", text := "操作は、要件・条件・検証結果を変えない", theorems := [``data_kept] },
   { id := "TREE-4", text := "開いた目標の下にはそれが挙げるすべての要件が、開いた要件の下には未形式化を含むすべての条件が並ぶ"
     theorems := [``tree_complete] },
   { id := "RES-1", text := "画面の題名・状態・件数・命題の各形式は、名指しした対象のものである", theorems := [``facts_ok] },
   { id := "RES-2", text := "「証明済み」は、現在の対象と一致する結果で、すべての命題が証明済みの条件だけに出る"
     theorems := [``shown_proved] },
   { id := "RES-3", text := "要件のページは、未形式化の条件を必ず未形式化と示す", theorems := [``unformalized_shown] },
   { id := "RES-4", text := "要件のページは、確認された反例のある条件を反例と示す", theorems := [``counterexample_shown] },
   { id := "RES-5", text := "現在の対象と一致しない結果は、現在の状態として出さず、一致しないことを示す"
     theorems := [``old_result_never_present, ``stale_said] },
   { id := "RES-6", text := "要件のページは、すべての条件とその状態・制限を、閉じていても示す"
     theorems := [``every_condition_shown] },
   { id := "RES-7", text := "開いた条件は、すべての命題の結果と、選んだ形式の内容を示す", theorems := [``every_proposition_shown] }]

end UiStudy
