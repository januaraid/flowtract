import Flowtract.Assess.Diagnosis

/-!
# Flowtract.Assess.Roots — an obstacle that only follows from others is told with where it comes from

While the nodes are examined, an obstacle that is there because of another node names that node (`Obstacle.roots`): the columns of a table are not
known because its node could not be analysed. When all reports are there, these names are followed to the nodes that have an obstacle of their own
(`settled`). What leads to no such node is counted as an obstacle of its own, so that nothing disappears.

Reasons about the list of the declared contracts stop every query that is analysed. The first node keeps the obstacle, the others point at it.
-/

namespace Flowtract.Assess

/-- 意味: 契約の宣言の一覧についての妨げのうち、同じ文が前のノードにもう挙がっているものに、そのノードをもとの妨げの場所として書いたもの。 -/
def shareLists : Std.HashMap String String → List NodeReport → List NodeReport
  | _, [] => []
  | seen, r :: rs =>
    let own := (r.obstacles.filter (·.feature == .matter .contractList)).map (·.detail)
    r.mapObstacles (fun o => if o.feature == .matter .contractList then { o with roots := (seen[o.detail]?).toList } else o) ::
      shareLists (own.foldl (fun h d => h.insertIfNew d r.name) seen) rs

/-- 意味: ノードの名前から、その妨げのもとになった妨げのあるノードの名前。自分の妨げが 1 つでもあれば、そのノード自身。`rs` は、診断した順。 -/
def rootsOf (rs : List NodeReport) : Std.HashMap String (List String) :=
  rs.foldl (fun h r => h.insert r.name (if r.obstacles.any (·.roots.isEmpty) then [r.name]
    else ((r.obstacles.flatMap (·.roots)).eraseDups.flatMap fun x => if x = r.name then [] else h.getD x []).eraseDups)) ∅

/-- 意味: 自分の妨げが 1 つでもあるノードの名前。 -/
def grounded (rs : List NodeReport) : List String := (rs.filter fun r => r.obstacles.any (·.roots.isEmpty)).map (·.name)

/-- 意味: 妨げ `o` のもとの場所を、`find` でたどり、自分の妨げのあるノード（`has`）だけにして、示す名前（`shown`）で書いたもの。 -/
def Obstacle.settle (find : String → List String) (has : String → Bool) (shown : String → String) (o : Obstacle) : Obstacle :=
  { o with roots := (((o.roots.flatMap find).filter has).map shown).eraseDups }

/-- 意味: ビューの前後の文だけのノードの診断は、ビューの診断にまとめられる（`joinSent`）。`names` の中のノード `x` の診断が、まとめた後に持つ名前。 -/
def joinedName (sentFor : String → Option String) (names : String → Bool) (x : String) : String :=
  match sentFor x with
  | some v => if names v && (sentFor v).isNone then v else x
  | none => x

/-- 意味: すべてのノードの診断（診断した順）の妨げに、もとの場所をたどって書いたもの。 -/
def settled (sentFor : String → Option String) (rs : List NodeReport) : List NodeReport :=
  let names := Lookup.setOf (rs.map (·.name))
  let rs := shareLists ∅ rs
  let find := rootsOf rs
  let has := Lookup.setOf (grounded rs)
  rs.map (·.mapObstacles (·.settle (find.getD · []) has.contains (joinedName sentFor names.contains)))

theorem shareLists_names (seen : Std.HashMap String String) (rs : List NodeReport) : (shareLists seen rs).map (·.name) = rs.map (·.name) := by
  induction rs generalizing seen with
  | nil => rfl
  | cons r rs ih => simp [shareLists, ih, NodeReport.mapObstacles]

theorem settled_names (sentFor : String → Option String) (rs : List NodeReport) : (settled sentFor rs).map (·.name) = rs.map (·.name) := by
  unfold settled
  dsimp only
  rw [List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (shareLists_names _ rs)

/-- 題名: ほかの妨げの結果とされる妨げには、もとの妨げのあるノードが必ずあり、そこには、何の結果でもない妨げがある

**What is not counted has something that is counted.** The place an obstacle is said to come from is a node of the diagnosis with an obstacle of its own, never another
consequence. So the places form no cycle.

変数:
* `sentFor` — ノードの名前から、そのノードが前後の文だけを持つビューの名前。ほかのノードでは無い
* `rs` — ノードの診断のすべて。診断した順
* `r` — もとの場所を書いた後の、その 1 つ
* `o` — その妨げ
* `x` — もとの場所とされたノード -/
theorem settled_grounded {sentFor : String → Option String} {rs : List NodeReport} {r : NodeReport} (hr : r ∈ settled sentFor rs) {o : Obstacle} (ho : o ∈ r.obstacles) {x : String} (hx : x ∈ o.roots) :
    ∃ s ∈ settled sentFor rs, joinedName sentFor (Lookup.setOf (rs.map (·.name))).contains s.name = x ∧ ∃ p ∈ s.obstacles, p.roots = [] := by
  unfold settled at hr ⊢
  dsimp only at hr ⊢
  generalize shareLists ∅ rs = l at hr ⊢
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr
  rw [NodeReport.obstacles_map] at ho
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ho
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hx)
  have hg := (List.mem_filter.1 hy).2
  rw [Lookup.setOf_contains, List.contains_iff_mem] at hg
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hg
  obtain ⟨hs, he⟩ := List.mem_filter.1 hs
  obtain ⟨p, hp, he⟩ := List.any_eq_true.1 he
  refine ⟨_, List.mem_map_of_mem hs, rfl, _, by rw [NodeReport.obstacles_map]; exact List.mem_map_of_mem hp, ?_⟩
  simp [Obstacle.settle, List.isEmpty_iff.1 he]

theorem mapObstacles_tells {f g : Obstacle → Obstacle} (hf : ∀ o, (f o).feature = o.feature ∧ (f o).detail = o.detail) {u v : NodeReport} (h : Tells u v) :
    Tells (u.mapObstacles f) (v.mapObstacles g) := by
  intro he hm ht
  have ht : v.name ∈ u.touched := by simpa [NodeReport.touched, NodeReport.mapObstacles, List.flatMap_map] using ht
  obtain ⟨o, ho, h1, h2⟩ := h he hm ht
  exact ⟨f o, by rw [NodeReport.obstacles_map]; exact List.mem_map_of_mem ho, (hf o).1.trans h1, (hf o).2.trans h2⟩

theorem shareLists_from {seen : Std.HashMap String String} {rs : List NodeReport} {y : NodeReport} (h : y ∈ shareLists seen rs) :
    ∃ r ∈ rs, ∃ f : Obstacle → Obstacle, (∀ o, (f o).feature = o.feature ∧ (f o).detail = o.detail) ∧ y = r.mapObstacles f := by
  induction rs generalizing seen with
  | nil => cases h
  | cons r rs ih =>
    rcases List.mem_cons.1 h with h | h
    · refine ⟨r, List.mem_cons_self, _, fun o => ?_, h⟩
      split <;> exact ⟨rfl, rfl⟩
    · obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem settled_from {sentFor : String → Option String} {rs : List NodeReport} {u : NodeReport} (hu : u ∈ settled sentFor rs) : ∃ a ∈ rs, Keeps a u := by
  unfold settled at hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  obtain ⟨a, ia, f, hf, rfl⟩ := shareLists_from ha
  refine ⟨a, ia, (mapObstacles_keeps hf a).trans (mapObstacles_keeps (f := _) ?_ _)⟩
  exact fun _ => ⟨rfl, rfl⟩

/-- 意味: もとの場所を書いても、仮の列で調べたという妨げは失われない。 -/
theorem settled_tells {sentFor : String → Option String} {rs : List NodeReport} (h : ∀ u ∈ rs, ∀ v ∈ rs, Tells u v) {u v : NodeReport}
    (hu : u ∈ settled sentFor rs) (hv : v ∈ settled sentFor rs) : Tells u v := by
  unfold settled at hu hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  obtain ⟨a, ia, f, hf, rfl⟩ := shareLists_from ha
  obtain ⟨b, ib, g, -, rfl⟩ := shareLists_from hb
  refine mapObstacles_tells (f := _) ?_ (mapObstacles_tells hf (h a ia b ib))
  exact fun _ => ⟨rfl, rfl⟩

/-- 意味: 妨げの並びのうち、数えるもの。ほかの妨げの結果にすぎないものを除く。除くと何も残らなければ、除かない。 -/
def rootObstacles (os : List Obstacle) : List Obstacle :=
  let own := os.filter (·.roots.isEmpty)
  if own.isEmpty then os else own

theorem rootObstacles_nil {os : List Obstacle} : rootObstacles os = [] ↔ os = [] := by
  unfold rootObstacles
  dsimp only
  constructor
  · intro h
    split at h
    · exact h
    · rename_i hn
      rw [h] at hn
      exact absurd rfl hn
  · rintro rfl
    rfl

end Flowtract.Assess
