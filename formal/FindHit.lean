import Trials

namespace KTreeGraph.GoodBag.Layout.Obstacle
open Composition Separator FullBag Blockers
variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i j : I} {n : Nat} {c : Coloring n} {h : Fin n} {b : Full}
    {s : GoodBag.Layout Z rank i} (o : s.Obstacle c h j b)
include o

/-- The exceptional tip contributes one copy of its colour. There is
no copy on the old face. An even total at the current tip therefore
requires an odd contribution from a particular other branch. -/
theorem odd_aux :
    ∃ l ∈ s.L, l ≠ j ∧ region G c (Z l).inside s.q (c b.tip).val = true := by
  classical
  have mq := s.qface o.sg o.has o.full
  have ed := o.sg.symm (o.geom.joined _ mq)
  have one : region G c (Z j).inside s.q (c b.tip).val = true := by
    have pred : (fun u => (Z j).inside u && G.edge s.q u &&
        decide ((c u).val = (c b.tip).val)) = (fun u => u == b.tip) := by
      funext u
      by_cases e : u = b.tip
      · change G.edge s.q b.tip = true at ed
        simp [e,o.geom.tip,ed]
      cases hu : (Z j).inside u
      · simp [e]
      have ne := o.pr (o.properties.2.2.2 u hu e)
      simp [e,Fin.val_inj,ne]
    unfold region parity
    rw [pred,← List.count_eq_countP,o.sg.nodup.count,if_pos (o.sg.ends ed).2.1]
    rfl
  have even : region G c (Scene.mask Z s.L) s.q (c b.tip).val = false := by
    rw [← o.beta_false _ mq]
    unfold region row
    congr 1
    funext u
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]
    refine ⟨fun t => ⟨t.1.2,t.2⟩,fun ⟨e,m⟩ => ⟨⟨?_,e⟩,m⟩⟩
    cases val : strict (Z i) s.q u
    · have mem := (s.geo.old o.sg u).mp ⟨e,val⟩
      exact (o.bag_ne u (.tail _ mem) m).elim
    exact List.any_eq_true.mpr (s.cover _ val)
  apply Classical.byContradiction
  intro no
  have all (L : List I) (nd : L.Nodup) (sub : L ⊆ s.L) :
      region G c (Scene.mask Z L) s.q (c b.tip).val = decide (j ∈ L) := by
    induction L with
    | nil =>
      simp only [List.not_mem_nil,decide_false]
      apply parity_of_false
      simp [Scene.mask]
    | cons l L ih =>
      obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
      have ml := sub (.head _)
      have rest : L ⊆ s.L := fun _ m => sub (.tail _ m)
      have split : region G c (Scene.mask Z (l :: L)) s.q (c b.tip).val =
          (region G c (Z l).inside s.q (c b.tip).val ^^
           region G c (Scene.mask Z L) s.q (c b.tip).val) := by
        unfold region
        rw [← parity_xor]
        congr 1
        funext u
        cases hu : (Z l).inside u
        · simp [Scene.mask,hu]
        have off : Scene.mask Z L u = false := by
          apply Bool.eq_false_iff.mpr
          intro m
          obtain ⟨r,mr,v⟩ := List.any_eq_true.mp m
          exact Bool.eq_false_iff.mp (s.separate _ ml r (rest mr)
            (fun eq => ne (eq.symm ▸ mr)) _ hu) v
        rw [show Scene.mask Z (l :: L) u = true from List.any_eq_true.mpr ⟨l,.head _,hu⟩,off]
        simp
      rw [split,ih nd' rest]
      by_cases eq : l = j
      · subst l
        simp [ne,one]
      have off : region G c (Z l).inside s.q (c b.tip).val = false :=
        Bool.eq_false_iff.mpr fun e => no ⟨l,ml,eq,e⟩
      simp [off,Ne.symm eq]
  rw [all s.L s.nd (fun _ m => m)] at even
  simp [o.has] at even

theorem resolve (size : 3 ≤ b.face.length)
    (avoid : ∀ l ∈ s.L, l ≠ j → ∀ v, (Z l).inside v = true →
      G.Adj (s.drop j) v → c v ≠ c b.tip) : Nonempty (Step Z rank i c) := by
  obtain ⟨l,ml,ne,hit⟩ := o.odd_aux
  exact o.changeI ml ne size (avoid _ ml ne) ⟨_,s.qface o.sg o.has o.full,hit⟩

end KTreeGraph.GoodBag.Layout.Obstacle
