import Depth
import Local

/-!
Section 5, changing one neighbour. The selected vertex starts an
increasing path. After its first step the path avoids the neighbourhood
of a. An earlier endpoint outside this set propagates back along the
path by the clique property of earlier neighbours.
-/
namespace KTreeGraph

variable {k n a u y z : Nat} {G : Graph} {M : List Nat}
    {d : Nat → Nat} {c : Coloring n} {h : Fin n}

private inductive Escape (G : Graph) (d : Nat → Nat) (a u : Nat) : Nat → Prop
  | start : Escape G d a u u
  | next {x y : Nat} (path : Escape G d a u x) (edge : G.Adj x y)
      (rise : d x < d y) (off : ¬ G.Adj a y) : Escape G d a u y

private theorem Escape.only (m : Escape G d a u y) (ay : G.Adj a y) : y = u := by
  cases m with
  | start => rfl
  | next _ _ _ off => exact (off ay).elim

private theorem Escape.above (m : Escape G d a u y) (base : d a < d u) : d a < d y := by
  induction m with
  | start => exact base
  | next _ _ lt _ ih => exact Nat.lt_trans ih lt

/-- Every outer neighbour of the swap region sees the chosen vertex.
It is either a itself or a neighbour of a. -/
private theorem Escape.outer (m : Escape G d a u y) (sg : Simple G)
    (o : BirthOrder G M d) (au : G.Adj a u) (before : d a < d u)
    (yz : G.Adj y z) (no : ¬ Escape G d a u z) :
    G.Adj z u ∧ (z = a ∨ G.Adj a z) := by
  induction m with
  | start =>
    refine ⟨sg.symm yz, ?_⟩
    by_cases za : z = a
    · exact .inl za
    right
    rcases Nat.lt_or_gt_of_ne (o.strict yz) with lt | gt
    · exact Classical.byContradiction fun off => no (.next .start yz lt off)
    exact o.earlier (sg.symm au) yz before gt (Ne.symm za)
  | @next x y path edge rise off ih =>
    have ay := Nat.lt_trans (path.above before) rise
    rcases Nat.lt_or_gt_of_ne (o.strict yz) with lt | gt
    · have az := Classical.byContradiction (fun miss =>
        no (.next (.next path edge rise off) yz lt miss))
      exact (off (o.earlier (sg.symm az) (sg.symm yz) (Nat.lt_trans ay lt) lt
        (fun eq => (Nat.ne_of_lt ay) (congrArg d eq)))).elim
    exact ih (o.earlier (sg.symm edge) yz rise gt (fun eq => no (eq ▸ path)))

/-- h need only be absent on boundary vertices which actually meet
the chosen vertex and on its neighbours of a. It may occur elsewhere. -/
theorem KTree.change_one_at (tree : KTree k G) (cl : Clique G M) (ma : a ∈ M)
    (Z : Composition.Zone G) (bd : Z.boundary = M) (p : Proper G c)
    (hu : Z.inside u = true) (au : G.Adj a u)
    (absent : ∀ v ∈ M, G.Adj v u → c v ≠ h)
    (free : ∀ y, Z.inside y = true → G.Adj a y → c y ≠ h) :
    ∃ S : Nat → Bool, LocalRepair.Exit G c S u h ∧
      (∀ y, S y = true → Z.inside y = true) ∧
      (∀ y, G.Adj a y → S y = true → y = u) ∧
      (∀ v ∈ M, ∀ y, G.Adj v y → S y = true → G.Adj v u) := by
  classical
  obtain ⟨d, o⟩ := tree.birth_order cl
  have sg := tree.simple
  have dis (v : Nat) (m : v ∈ M) : Z.inside v = false :=
    Z.disjoint _ (bd.symm ▸ m)
  have base (v : Nat) (m : v ∈ M) : d v < d u :=
    o.root u (sg.ends au).2.1 (fun hu' => Bool.eq_false_iff.mp (dis u hu') hu) v m
  have sub (y : Nat) (m : Escape G d a u y) : Z.inside y = true := by
    induction m with
    | start => exact hu
    | @next x y path edge rise _ ih =>
      cases e : Z.inside y with
      | true => rfl
      | false =>
        have my : y ∈ M := bd ▸ Z.separate ih e edge
        have mx : x ∉ M := fun hx => Bool.eq_false_iff.mp (dis _ hx) ih
        exact (Nat.lt_asymm rise (o.root x (sg.ends edge).1 mx y my)).elim
  let S := fun y => decide (Escape G d a u y)
  have yes (y : Nat) : S y = true ↔ Escape G d a u y := by simp [S]
  refine ⟨S, ⟨(yes _).mpr .start, ?_⟩, fun y sy => sub y ((yes _).mp sy),
    fun y ay sy => ((yes _).mp sy).only ay, ?_⟩
  · intro y z yz sy sz
    have no : ¬ Escape G d a u z := fun m => Bool.eq_false_iff.mp sz ((yes _).mpr m)
    obtain ⟨zu, az⟩ := ((yes _).mp sy).outer sg o au (base a ma) yz no
    refine ⟨?_, fun _ => p zu⟩
    cases inz : Z.inside z with
    | false =>
      have mz : z ∈ M := bd ▸ Z.separate hu inz (sg.symm zu)
      exact absent z mz zu
    | true =>
      exact free z inz (az.resolve_left fun eq => Bool.eq_false_iff.mp (dis z (eq.symm ▸ ma)) inz)
  intro v mv y vy sy
  have no : ¬ Escape G d a u v := fun m => Bool.eq_false_iff.mp (dis v mv) (sub v m)
  exact (((yes _).mp sy).outer sg o au (base a ma) (sg.symm vy) no).1

theorem KTree.change_one (tree : KTree k G) (cl : Clique G M) (ma : a ∈ M)
    (Z : Composition.Zone G) (bd : Z.boundary = M) (p : Proper G c)
    (hu : Z.inside u = true) (au : G.Adj a u)
    (absent : ∀ v ∈ M, ∀ y, Z.inside y = true → G.Adj v y → c v ≠ h)
    (free : ∀ y, Z.inside y = true → G.Adj a y → c y ≠ h) :
    ∃ S : Nat → Bool, LocalRepair.Exit G c S u h ∧
      (∀ y, S y = true → Z.inside y = true) ∧
      (∀ y, G.Adj a y → S y = true → y = u) ∧
      (∀ v ∈ M, ∀ y, G.Adj v y → S y = true → G.Adj v u) :=
  tree.change_one_at cl ma Z bd p hu au (fun v mv vu => absent v mv u hu vu) free

end KTreeGraph
