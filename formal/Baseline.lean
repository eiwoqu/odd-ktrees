import OneNeighbor
import Orientation
import Changes

/-!
Section 7. The canonical colouring is aligned with the actual colours
on the front bag. Only auxiliary components are refilled.
-/

namespace KTreeGraph
open Composition Incidence

variable {k n : Nat} {G : Graph} {M : List Nat} {c : Coloring n}

/-- Use the colours of an arbitrarily precoloured bag as the entire
palette for a proper canonical colouring of the graph. -/
theorem KTree.aligned (tree : KTree k G) (cl : Clique G M)
    (len : M.length = k+1) (pr : Proper G c) :
    ∃ f : Coloring n, Proper G f ∧ (∀ u ∈ M, f u = c u) ∧
      ∀ y, ∃ u ∈ M, f y = c u := by
  obtain ⟨g, pg⟩ := tree.canonical_exists
  have pm : Proper (complete M) g := by
    intro x y adj
    obtain ⟨mx, my, ne⟩ := complete_adj.mp adj
    exact pg (cl.pair mx my ne)
  have all (w : Fin (k+1)) : ∃ u ∈ M, g u = w :=
    (KTree.base cl.nodup len).onto pm w
  let rep := fun w => (all w).choose
  have spec (w) : rep w ∈ M ∧ g (rep w) = w := (all w).choose_spec
  let f := fun y => c (rep (g y))
  refine ⟨f, ?_, ?_, fun y => ⟨_, (spec (g y)).1, rfl⟩⟩
  · intro x y adj
    apply pr
    apply cl.pair (spec _).1 (spec _).1
    intro eq
    exact pg adj ((spec _).2.symm.trans ((congrArg g eq).trans (spec _).2))
  intro u mu
  apply congrArg c
  exact Classical.byContradiction fun ne =>
    pg (cl.pair (spec _).1 mu ne) (spec _).2

namespace GoodBag.Layout
variable {I : Type} {Z : I → Zone G} {rank : I → Nat} {i j l : I} {h β : Fin n}
    {b : Full} {s : GoodBag.Layout Z rank i} {f g : Coloring n} {u : Nat}

structure Reference (s : GoodBag.Layout Z rank i) (c : Coloring n) (h : Fin n)
    (j : I) (b : Full) (f : Coloring n) : Prop where
  proper : Proper G f
  fixed : ∀ y, (∀ l ∈ s.L, l ≠ j → (Z l).inside y = false) → f y = c y
  free : ∀ y, (Z i).inside y = true → f y ≠ h
  avoid : ∀ l ∈ s.L, l ≠ j → ∀ u, (Z l).inside u = true →
    G.Adj (s.drop j) u → f u ≠ c b.tip
  first : ∀ l ∈ s.L, l ≠ j → ∃ u, (Z l).inside u = true ∧ f u = c (s.drop l) ∧
    ∀ v ∈ s.q :: s.T, v ≠ s.drop l → G.Adj v u

structure Trial (s : GoodBag.Layout Z rank i) (f : Coloring n) (h : Fin n)
    (j l : I) (β : Fin n) (u : Nat) (g : Coloring n) : Prop where
  proper : Proper G g
  fixed : ∀ v, (Z l).inside v = false → g v = f v
  free : ∀ v, (Z i).inside v = true → g v ≠ h
  chosen : g u = β
  only : ∀ v, G.Adj (s.drop j) v → v ≠ u → g v = f v
  touch : ∀ v ∈ s.q :: s.T, ∀ y, G.Adj v y → g y ≠ f y → G.Adj v u

theorem Reference.front (r : Reference s c h j b f) (v : Nat) (mv : v ∈ s.q :: s.T) :
    f v = c v := r.fixed _ fun l ml _ => (Z l).disjoint _ ((s.common l ml).symm ▸ mv)

theorem Reference.main (r : Reference s c h j b f) (mj : j ∈ s.L)
    (u : Nat) (hu : (Z j).inside u = true) : f u = c u :=
  r.fixed _ fun l ml ne => s.separate j mj l ml ne.symm u hu

theorem Obstacle.front_clique (o : s.Obstacle c h j b) : Clique G (s.q :: s.T) := by
  have qv := (o.sg.ends (s.geo.joined _ (s.seat _ o.has))).1
  refine ⟨List.nodup_cons.mpr ⟨s.qnot o.sg, s.geo.face.nodup⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact qv
    exact s.geo.face.subset m
  intro x y hx hy diff
  rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
  · contradiction
  · exact s.geo.joined _ my
  · exact o.sg.symm (s.geo.joined _ mx)
  exact s.geo.face.pair mx my diff

theorem Reference.trial (r : Reference s c h j b f) (o : s.Obstacle c h j b)
    (tree : KTree k G) (ml : l ∈ s.L) (ne : l ≠ j)
    (hu : (Z l).inside u = true) (au : G.Adj (s.drop j) u) :
    ∃ g, Trial s f h j l (c b.tip) u g := by
  have ma : s.drop j ∈ s.q :: s.T := .tail _ (s.seat _ o.has)
  obtain ⟨S, cut, sub, only, touch⟩ := tree.change_one o.front_clique ma (Z l)
    (s.common l ml) r.proper hu au (h := c b.tip)
    (fun v mv _ _ _ => (r.front _ mv).symm ▸ o.bag_ne v mv) (r.avoid l ml ne)
  let g := LocalRepair.swapped f S (f u) (c b.tip)
  have fixed (v) (no : S v ≠ true) : g v = f v := by simp [g, LocalRepair.swapped, no]
  have diff : h ≠ f u := (r.free _ (Bool.and_eq_true .. |>.mp (s.inside _ ml u hu)).1).symm
  have other : h ≠ c b.tip := (o.all_free o.has _ o.geom.tip).symm
  refine ⟨g, cut.proper o.sg r.proper, ?_, ?_, ?_, ?_, ?_⟩
  · intro v no
    exact fixed v fun e => Bool.eq_false_iff.mp no (sub v e)
  · intro v hv eq
    exact r.free _ hv ((LocalRepair.swapped_away diff other _).mp eq)
  · simp [g, LocalRepair.swapped, cut.chosen, LocalRepair.trans]
  · intro v av nv
    exact fixed v fun m => nv (only _ av m)
  intro v mv y vy changed
  exact touch v mv y vy (Classical.byContradiction fun no => changed (fixed y no))

/-- Every occupied auxiliary face has an insertion adjacent to all of
its seats. For actual directions this is proved below from the atlas. -/
def Starts (s : GoodBag.Layout Z rank i) (j : I) : Prop :=
  ∀ l ∈ s.L, l ≠ j → ∃ u, (Z l).inside u = true ∧
    ∀ v ∈ s.q :: s.T, v ≠ s.drop l → G.Adj v u

theorem Obstacle.reference (o : s.Obstacle c h j b) (tree : KTree k G)
    (size : s.T.length = k) (start : Starts s j) : ∃ f, Reference s c h j b f := by
  classical
  obtain ⟨g, pg, front, range⟩ := tree.aligned o.front_clique (by simp [size]) o.pr
  have avoid (u : Nat) : g u ≠ c b.tip := by
    obtain ⟨v, mv, e⟩ := range u
    rw [e]
    exact o.bag_ne _ mv
  let aux := fun u => ∃ l ∈ s.L, l ≠ j ∧ (Z l).inside u = true
  let f := fun u => if aux u then (if g u = h then c b.tip else g u) else c u
  have cross (x y) (hx : aux x) (hy : ¬aux y) (e : G.Adj x y) : y ∈ s.q :: s.T := by
    obtain ⟨l, ml, ne, mx⟩ := hx
    rw [← s.common l ml]
    exact (Z l).separate mx (Bool.eq_false_iff.mpr fun m => hy ⟨l,ml,ne,m⟩) e
  have cut (x y) (hx : aux x) (hy : ¬aux y) (e : G.Adj x y) : f x ≠ f y := by
    have my := cross x y hx hy e
    simp only [f, if_pos hx, if_neg hy]
    split
    · exact (o.bag_ne y my).symm
    exact fun eq => pg e (eq.trans (front y my).symm)
  have free (y) (hy : aux y) : f y ≠ h := by
    simp only [f, if_pos hy]
    split
    · exact o.all_free o.has _ o.geom.tip
    assumption
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y e
    by_cases hx : aux x
    · by_cases hy : aux y
      · simp only [f, if_pos hx, if_pos hy]
        split <;> split
        · rename_i a b'
          exact (pg e (a.trans b'.symm)).elim
        · exact (avoid _).symm
        · exact avoid _
        exact pg e
      exact cut x y hx hy e
    by_cases hy : aux y
    · exact (cut y x hy hx (o.sg.symm e)).symm
    simpa only [f, if_neg hx, if_neg hy] using o.pr e
  · intro y no
    exact if_neg (show ¬aux y from fun ⟨l,ml,ne,m⟩ =>
      Bool.eq_false_iff.mp (no l ml ne) m)
  · intro y hy
    by_cases m : aux y
    · exact free _ m
    simpa only [f, if_neg m] using o.free y hy
  · intro l ml ne u hu au
    have ma : s.drop j ∈ s.q :: s.T := .tail _ (s.seat _ o.has)
    have diff : g u ≠ h := fun eq =>
      pg au (((front _ ma).trans o.omitted).trans eq.symm)
    have m : aux u := ⟨l, ml, ne, hu⟩
    simpa only [f, if_pos m, if_neg diff] using avoid u
  intro l ml ne
  obtain ⟨u, hu, adj⟩ := start l ml ne
  refine ⟨u, hu, ?_, adj⟩
  obtain ⟨v, mv, eq⟩ := range u
  have id : v = s.drop l := Classical.byContradiction fun diff =>
    pg (adj v mv diff) ((front _ mv).trans eq.symm)
  have diff : g u ≠ h := by
    intro e
    have cv : c v = c (s.drop j) := (eq.symm.trans e).trans o.omitted.symm
    have same := o.inject mv (.tail _ (s.seat _ o.has)) (congrArg Fin.val cv)
    exact ne (s.unique l ml j o.has (id.symm.trans same))
  have m : aux u := ⟨l, ml, ne, hu⟩
  simpa only [f, if_pos m, if_neg diff, id] using eq

end GoodBag.Layout

namespace Incidence
variable {B F : List Node} {i j : Direction} {h : Fin n} {b d : Full}

/-- A first insertion can be chosen even in a grouped direction whose
face leads to several bags and therefore has no full descriptor. -/
theorem Atlas.starts (A : Atlas k G B F) (tree : KTree k G)
    (hd : (A.branch tree i).full = some d) (j : Direction) :
    GoodBag.Layout.Starts (A.goodLayout tree hd) j := by
  intro l ml _
  change l ∈ children B F (d.tip :: d.face) (node d.face) at ml
  have bag := (A.full_edge (A.branch_full tree hd).endpoint).1
  obtain ⟨same, _, x, hx⟩ := mem_children.mp ml
  obtain ⟨t, ht, ne, inc, hxt⟩ := A.first_bag bag hx
  have face := (A.bag_out bag hx.first).1
  obtain ⟨u, tu, off, _⟩ := A.omission face ht inc
  have inside := A.subregion hx.first ne (Inside.at_node hxt.first tu off)
  refine ⟨u, (A.branch_iff tree).mpr ?_, ?_⟩
  · rw [same]
    exact inside
  intro v mv diff
  have fv := (A.drop_spec bag ml).2.2 v |>.mpr ⟨mv, diff⟩
  have tv := inc fv
  obtain ⟨s, cl, _, eq⟩ := A.bags _ ht
  rw [eq] at tu tv
  exact cl.pair tv tu (fun e => off (e ▸ fv))

theorem Atlas.reference (A : Atlas k G B F) (tree : KTree k G)
    (hd : (A.branch tree i).full = some d)
    (o : (A.goodLayout tree hd).Obstacle c h j b) :
    ∃ f, GoodBag.Layout.Reference (A.goodLayout tree hd) c h j b f :=
  o.reference tree (A.branch_full tree hd).size (A.starts tree hd j)

end Incidence
end KTreeGraph
