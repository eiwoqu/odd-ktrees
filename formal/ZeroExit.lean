import Orientation

/-!
Section 5. Follow the branch containing a given vertex. In a proper
(k+2)-colouring missing h on the bag and the branch, crossing a face
forces the newly introduced vertex to copy the colour just dropped.
The induction counts incidence nodes, so no birth order is assumed.
-/

namespace KTreeGraph.Incidence
open Composition

variable {k q v x y z : Nat} {G : Graph} {B F : List Node} {p t a : Node}
    {c : Coloring (k+2)} {h : Fin (k+2)}

private theorem bag_pair (A : Atlas k G B F) (ha : a ∈ B)
    (ax : a x) (ay : a y) (ne : x ≠ y) : G.Adj x y := by
  obtain ⟨s, cl, _, eq⟩ := A.bags _ ha
  rw [eq] at ax ay
  exact cl.pair ax ay ne

/-- A second absent colour would leave too few colours for a bag. -/
private theorem bag_palette (A : Atlas k G B F) (pr : Proper G c)
    (hp : p ∈ B) (clear : ∀ u, p u → c u ≠ h) (fresh : c z ≠ h) :
    ∃ u, p u ∧ c u = c z := by
  obtain ⟨s, cl, size, rfl⟩ := A.bags _ hp
  have off : h ∉ s.map c := by
    intro m
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp m
    exact clear u hu eq
  by_cases m : c z ∈ s.map c
  · exact List.mem_map.mp m
  have nd := List.nodup_cons.mpr ⟨show c z ∉ h :: s.map c from fun mem =>
    (List.mem_cons.mp mem).elim fresh m, List.nodup_cons.mpr ⟨off, cl.colors pr⟩⟩
  have le := nd.length_le_of_subset (l₂ := List.finRange (k+2)) (fun u _ => List.mem_finRange u)
  simp only [List.length_cons, List.length_map, List.length_finRange] at le
  omega

/-- The new tip copies exactly the old vertex omitted by the crossed face. -/
theorem Atlas.copy_across (A : Atlas k G B F) (pr : Proper G c)
    (hp : p ∈ B) (ht : t ∈ F) (ha : a ∈ B) (tp : incl t p) (ta : incl t a)
    (clear : ∀ u, p u → c u ≠ h) (fresh : c z ≠ h) (az : a z) (tz : ¬t z)
    (py : p y) (ty : ¬t y) : c z = c y := by
  obtain ⟨u, pu, cu⟩ := bag_palette A pr hp clear fresh
  have tu : ¬ t u := fun m => pr (bag_pair A ha (ta m) az (fun e => tz (e ▸ m))) cu
  obtain ⟨r, _, _, eq⟩ := A.omission ht hp tp
  have ur : u = r := Classical.byContradiction fun ne => tu ((eq _).mpr ⟨pu, ne⟩)
  have yr : y = r := Classical.byContradiction fun ne => ty ((eq _).mpr ⟨py, ne⟩)
  exact cu.symm.trans (congrArg c (ur.trans yr.symm))

private theorem loses_one (A : Atlas k G B F)
    (hp : p ∈ B) (ht : t ∈ F) (tp : incl t p)
    (pq : p q) (pv : p v) (ne : q ≠ v) (no : ¬t q) : t v := by
  obtain ⟨r, _, _, eq⟩ := A.omission ht hp tp
  have qr : q = r := Classical.byContradiction fun e => no ((eq _).mpr ⟨pq, e⟩)
  exact (eq _).mpr ⟨pv, fun e => ne (qr.trans e.symm)⟩

/-- A single descent yields either the pair of adjacencies or the
first vertex beyond a face that loses q. -/
private theorem descend (A : Atlas k G B F) (tree : KTree k G) (pr : Proper G c)
    (ne : q ≠ v) (bound : Nat) (small : (destinations B F p t).length < bound)
    (hp : p ∈ B) (pq : p q) (pv : p v)
    (clear : ∀ u, p u → c u ≠ h) (free : ∀ u, Inside B F p t u → c u ≠ h)
    (avoid : ∀ u, Inside B F p t u → G.Adj u q → c u ≠ c v)
    (hx : Inside B F p t x) :
    (G.Adj x q ∧ G.Adj x v) ∨
    (¬G.Adj x q ∧ ∃ z, Inside B F p t z ∧ G.Adj z v ∧ ¬G.Adj z q ∧ c z = c q) := by
  induction bound generalizing p t with
  | zero => omega
  | succ n ih =>
    obtain ⟨ht, tp⟩ := A.bag_out hp hx.first
    obtain ⟨a, ha, ap, ta, hx'⟩ := A.first_bag hp hx
    obtain ⟨z, az, tz, shape⟩ := A.omission ht ha ta
    have hz : Inside B F p t z := A.subregion hx.first ap (.at_node hx'.first az tz)
    have cross {y : Nat} := A.copy_across (y := y) pr hp ht ha tp ta clear (free z hz) az tz
    have joins (u : Nat) (tu : t u) : G.Adj z u :=
      bag_pair A ha az (ta tu) (fun e => tz (e.symm ▸ tu))
    by_cases tq : t q
    · have tv : t v := Classical.byContradiction fun no =>
        avoid z hz (joins q tq) (cross pv no)
      rcases (A.inside_split hx'.first).mp hx' with ⟨ax, tx⟩ | ⟨u, ut, further⟩
      · have xz : x = z := Classical.byContradiction fun diff => tx ((shape _).mpr ⟨ax, diff⟩)
        exact .inl (xz.symm ▸ And.intro (joins q tq) (joins v tv))
      have sub (y : Nat) (m : Inside B F a u y) : Inside B F p t y :=
        A.subregion hx.first ap (A.subregion hx'.first ut m)
      have nextClear (y : Nat) (ay : a y) : c y ≠ h := by
        by_cases e : y = z
        · exact e.symm ▸ free z hz
        exact clear y (tp ((shape _).mpr ⟨ay, e⟩))
      have lt := Nat.lt_trans (A.decrease hx'.first ut) (A.decrease hx.first ap)
      rcases ih (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ small))
          ha (ta tq) (ta tv) nextClear (fun y m => free y (sub y m))
          (fun y m => avoid y (sub y m)) further with both | ⟨no, y, hy, tail⟩
      · exact .inl both
      exact .inr ⟨no, y, sub y hy, tail⟩
    have off (y : Nat) (hy : Inside B F p t y) : ¬G.Adj y q := by
      intro adj
      rcases A.neighbor tree hy adj with g | f
      · exact g.1 pq
      exact tq f.2
    exact .inr ⟨off x hx, z, hz, joins v (loses_one A hp ht tp pq pv ne tq),
      off z hz, cross pq tq⟩

/-- The branch may begin through a face of any degree. No successful
recolouring, parity equation or domination hypothesis is used here. -/
theorem Atlas.zero_exit (A : Atlas k G B F) (tree : KTree k G) (pr : Proper G c)
    (hp : p ∈ B) (pq : p q) (pv : p v) (ne : q ≠ v)
    (clear : ∀ u, p u → c u ≠ h) (free : ∀ u, Inside B F p t u → c u ≠ h)
    (avoid : ∀ u, Inside B F p t u → G.Adj u q → c u ≠ c v)
    (miss : ∃ x, Inside B F p t x ∧ ¬G.Adj x q) :
    (∀ u, Inside B F p t u → G.Adj u q → G.Adj u v) ∧
    ∃ z, Inside B F p t z ∧ G.Adj z v ∧ ¬G.Adj z q ∧ c z = c q := by
  have go := fun {x} (hx : Inside B F p t x) =>
    descend A tree pr ne _ (Nat.lt_succ_self _) hp pq pv clear free avoid hx
  refine ⟨fun _ hx adj => ((go hx).resolve_right (fun bad => bad.1 adj)).2, ?_⟩
  obtain ⟨x, hx, no⟩ := miss
  exact ((go hx).resolve_left (fun bad => no bad.1)).2

variable {i j : Direction}

/-- The same conclusion directly in the language of the bag algorithm.
Only its geometry and the shared child boundary are needed from L. -/
theorem Atlas.layout_zero_exit (A : Atlas k G B F) (tree : KTree k G)
    (L : GoodBag.Layout (A.branch tree) (rank B F) i)
    (mj : j ∈ L.L) (mv : v ∈ L.T) (pr : Proper G c)
    (clear : ∀ u ∈ L.T, c u ≠ h)
    (free : ∀ u, (A.branch tree i).inside u = true → c u ≠ h)
    (avoid : ∀ u, (A.branch tree j).inside u = true → G.Adj u L.q → c u ≠ c v)
    (miss : ∃ u, (A.branch tree j).inside u = true ∧ ¬G.Adj u L.q) :
    (∀ u, (A.branch tree j).inside u = true → G.Adj u L.q → G.Adj u v) ∧
    ∃ z, (A.branch tree j).inside z = true ∧ G.Adj z v ∧ ¬G.Adj z L.q ∧ c z = c L.q := by
  have spec := A.branch_full tree L.geo.full
  have bag : node (L.q :: L.T) ∈ B := (A.full_edge spec.endpoint).1
  have common : j.1 = L.q :: L.T := L.common j mj
  have missing (u : Nat) (hu : node (L.q :: L.T) u) : c u ≠ h := by
    rcases List.mem_cons.mp hu with rfl | m
    · exact free _ L.geo.tip
    exact clear _ m
  have sub (u : Nat) (m : (A.branch tree j).inside u = true) :
      (A.branch tree i).inside u = true := (Bool.and_eq_true _ _ |>.mp (L.inside j mj u m)).1
  have link (u : Nat) : (A.branch tree j).inside u = true ↔
      Inside B F (node (L.q :: L.T)) j.2 u := by rw [A.branch_iff tree, common]
  have childFree (u : Nat) (m : Inside B F (node (L.q :: L.T)) j.2 u) : c u ≠ h :=
    free u (sub u ((link u).mpr m))
  have diff : L.q ≠ v := fun eq => spec.fresh (eq.symm ▸ mv)
  simp only [link] at avoid miss ⊢
  exact A.zero_exit tree pr bag (.head _) (.tail _ mv) diff missing childFree avoid miss

theorem Atlas.child_zero_exit (A : Atlas k G B F) (tree : KTree k G)
    {d : Full} (hd : (A.branch tree i).full = some d)
    (mj : j ∈ (A.goodLayout tree hd).L) (mv : v ∈ d.face) (pr : Proper G c)
    (clear : ∀ u ∈ d.face, c u ≠ h)
    (free : ∀ u, (A.branch tree i).inside u = true → c u ≠ h)
    (avoid : ∀ u, (A.branch tree j).inside u = true → G.Adj u d.tip → c u ≠ c v)
    (miss : ∃ u, (A.branch tree j).inside u = true ∧ ¬G.Adj u d.tip) :
    (∀ u, (A.branch tree j).inside u = true → G.Adj u d.tip → G.Adj u v) ∧
    ∃ z, (A.branch tree j).inside z = true ∧ G.Adj z v ∧ ¬G.Adj z d.tip ∧ c z = c d.tip :=
  A.layout_zero_exit tree (A.goodLayout tree hd) mj mv pr clear free avoid miss

end KTreeGraph.Incidence
