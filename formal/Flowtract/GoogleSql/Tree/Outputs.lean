import Flowtract.GoogleSql.Tree.PlainEv
import Flowtract.GoogleSql.Tree.JoinFilter

/-!
# Flowtract.GoogleSql.Tree.Outputs — the output columns of a converted statement are columns of its rows
-/

namespace Flowtract.GoogleSql.Tree

/-- 題名: 変換できた問い合わせ文の出力の列は、どれも、走査の結果の列である

変数:
* `D` — 解析木の宣言
* `s` — 問い合わせ文
* `r` — 出力の列と実行計画 -/
theorem Stmt.conv_outputs {D : Decls} {s : Stmt} {r : List (String × Core.SqlType) × Core.Rel} (h : s.conv D = .ok r) : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids := by
  have h := Stmt.conv_ok h
  have hh : s.scan.head = (s.scan.plain D.externs).head :=
    (Scan.plain_same (D := D) (w := ⟨⟨⟨0, by decide⟩, .plain⟩, fun _ _ _ => .error .argument⟩) (node := "") s.scan (x := .mk (fun _ _ => False) []) (x' := .mk (fun _ _ => False) []) ⟨rfl, fun _ => trivial⟩).head
  unfold Stmt.convPlain at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i P h1
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i ps h2
        intro c hc
        obtain ⟨i, -, h3⟩ := Each.of_mem (Each.flip (mapM_ok h2)) c hc
        unfold place at h3
        split at h3
        · rename_i j h4
          obtain ⟨h5, h6, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h4
          have h7 := List.getElem_mem h5
          obtain ⟨d, hd, e⟩ := List.mem_map.1 h7
          rw [← e] at h6
          rw [hh, Head.ids]
          exact List.mem_map.2 ⟨d, conv_cols h1 ▸ hd, by simpa using h6⟩
        · cases h3

end Flowtract.GoogleSql.Tree
