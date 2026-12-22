import Shadow

/-!
Section 5, restoring the d-coordinate at the original v. Only the
neighbours of v are prescribed in B. The rest of B is filled by Shadow.
-/
namespace KTreeGraph.Pivot
open Composition Shadow

variable {k n q v z u : Nat} {G : Graph} {B : Zone G} {T : List Nat}
  {c g : Coloring n} {h : Fin n}

/-- Common neighbours of two different nonadjacent vertices form a clique.
Root the birth order at q. Each common neighbour must precede z. -/
theorem common (tree : KTree k G) (diff : z ≠ q) (nqz : ¬G.Adj q z)
    (qu : G.Adj q u) (zu : G.Adj z u) (qv : G.Adj q v) (zv : G.Adj z v)
    (ne : u ≠ v) : G.Adj u v := by
  have root : Clique G [q] := by
    refine ⟨by simp,fun y m => (List.mem_singleton.mp m).symm ▸ (tree.simple.ends qu).1,?_⟩
    intro a b ha hb no
    exact (no ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)).elim
  obtain ⟨dep,o⟩ := tree.birth_order root
  have outside : loose G (fun _ => true) q z :=
    ⟨rfl,fun m => m.elim diff nqz⟩
  have lt (y : Nat) (qy : G.Adj q y) (zy : G.Adj z y) : dep y < dep z :=
    inward tree.simple o (fun _ _ _ no => by contradiction) outside
      (fun m => m.2 (.inr qy)) zy
  exact o.earlier zu zv (lt u qu zu) (lt v qv zv) ne

/-- The old and current colours of a neighbour on the prescribed part
of the branch. Only u may have a new colour there. -/
private theorem nearby (bd : B.boundary = q :: T) (mv : v ∈ T)
    (old : ∀ t ∈ q :: T, g t = c t) (absent : ∀ t ∈ q :: T, c t ≠ h)
    (free : ∀ t, B.inside t = true → c t ≠ h)
    (same : ∀ t, B.inside t = true → G.Adj v t → t ≠ u → g t = c t)
    {x y : Nat} (ix : B.inside x = true) (hy : ¬loose G B.inside v y) (xy : G.Adj x y) :
    c y ≠ h ∧ (y ≠ u → g y = c y) := by
  cases iy : B.inside y
  · have m := B.separate ix iy xy
    rw [bd] at m
    exact ⟨absent _ m,fun _ => old _ m⟩
  have starY : star G v y := Classical.byContradiction fun no => hy ⟨iy,no⟩
  have ne : y ≠ v := fun eq => Bool.eq_false_iff.mp
    (B.disjoint y (by rw [bd,eq]; exact .tail _ mv)) iy
  exact ⟨free _ iy,same _ iy (starY.resolve_left ne)⟩

/-- The pivot is chosen in B, and u can lie in B or in another branch.
All comparisons with c are restricted to the old bag and to the
neighbourhood of v inside B. In particular no hypothesis on the current
colours deeper in B is used, apart from properness. -/
theorem repair (tree : KTree k G) (bd : B.boundary = q :: T)
    (cl : Clique G (q :: T)) (mv : v ∈ T) (p : Proper G c) (pg : Proper G g)
    (old : ∀ t ∈ q :: T, g t = c t) (absent : ∀ t ∈ q :: T, c t ≠ h)
    (free : ∀ t, B.inside t = true → c t ≠ h)
    (inside : B.inside z = true) (vz : G.Adj v z) (nqz : ¬G.Adj q z)
    (dz : c z = c q) (qu : G.Adj q u) (now : g u = h)
    (retained : ∀ t, B.inside t = true → G.Adj q t → G.Adj v t)
    (same : ∀ t, B.inside t = true → G.Adj v t → t ≠ u → g t = c t) :
    ∃ e : Coloring n, Proper G e ∧ (∀ t, B.inside t = false → e t = g t) ∧
      (∀ t, G.Adj q t → e t = g t) ∧
      multiplicity G g v (c q) = multiplicity G e v (c q) + 1 ∧
      Within (fun i => i = c q ∨ i = c u ∨ i = h) g e := by
  classical
  have sg := tree.simple
  have vM : v ∈ q :: T := .tail _ mv
  have zq : z ≠ q := fun e =>
    Bool.eq_false_iff.mp (B.disjoint z (by rw [bd,e]; exact .head _)) inside
  have zu : z ≠ u := fun e => nqz (e.symm ▸ qu)
  have gz : g z = c q := (same z inside vz zu).trans dz
  have qh := absent q (.head _)
  have boundary : ∀ ⦃x y⦄, loose G B.inside v x → B.inside y = false → G.Adj x y →
      star G v y := by
    intro x y hx hy edge
    have m := B.separate hx.1 hy edge
    rw [bd] at m
    by_cases eq : y = v
    · exact .inl eq
    exact .inr (cl.pair vM m (Ne.symm eq))
  let W : Fin n → Prop := fun i => i = c q ∨ i = c u ∨ i = h
  let shift := fun t => G.Adj z u ∧ B.inside t = true ∧ G.Adj v t ∧ G.Adj z t ∧ c t = c u
  let pivot := if G.Adj z u then c u else h
  let d : Coloring n := fun t => if t = z then pivot else if shift t then h else g t
  have shiftOld (t) (m : shift t) (ne : t ≠ u) : g t = c u :=
    (same t m.2.1 m.2.2.1 ne).trans m.2.2.2.2
  have dZ : d z = pivot := by simp [d]
  have dShift (t) (m : shift t) : d t = h := by
    have ne := Ne.symm (sg.ends m.2.2.2.1).2.2
    simp [d,ne,m]
  have fixed (t) (ne : t ≠ z) (off : ¬shift t) : d t = g t := by simp [d,ne,off]
  have moves : Within W g d := by
    intro t
    by_cases eq : t = z
    · subst t
      exact .inr ⟨.inl gz,by rw [dZ]; unfold pivot; split <;> simp [W]⟩
    by_cases m : shift t
    · by_cases tu : t = u
      · exact .inl ((dShift t m).trans ((congrArg g tu).trans now).symm)
      exact .inr ⟨.inr (.inl (shiftOld t m tu)),.inr (.inr (dShift t m))⟩
    exact .inl (fixed t eq m)
  have unique (y) (qy : G.Adj q y) (zy : G.Adj z y) (adj : G.Adj z u)
      (color : c y = c u) : y = u := by
    exact Classical.byContradiction fun ne =>
      p (common tree zq nqz qy zy qu adj ne) color
  have cross (y) (hy : ¬loose G B.inside v y) (zy : G.Adj z y) :
      d z ≠ d y := by
    have ne := Ne.symm (sg.ends zy).2.2
    obtain ⟨ch,prior⟩ := nearby bd mv old absent free same inside hy zy
    rw [dZ]
    by_cases adj : G.Adj z u
    · have ui : B.inside u = true := by
        cases iu : B.inside u
        · have m := B.separate inside iu adj
          rw [bd] at m
          exact (absent _ m ((old _ m).symm.trans now)).elim
        · rfl
      have xh := free u ui
      rw [show pivot = c u from if_pos adj]
      by_cases m : shift y
      · rw [dShift y m]; exact xh
      rw [fixed y ne m]
      by_cases yu : y = u
      · rw [yu,now]; exact xh
      rw [prior yu]
      intro eq
      cases iy : B.inside y
      · have inM := B.separate inside iy zy
        rw [bd] at inM
        have qy : q ≠ y := fun e => nqz (e.symm ▸ sg.symm zy)
        exact yu (unique _ (cl.pair (.head _) inM qy) zy adj eq.symm)
      · have near : star G v y := Classical.byContradiction fun no => hy ⟨iy,no⟩
        have yv : y ≠ v := fun a => Bool.eq_false_iff.mp
          (B.disjoint y (by rw [bd,a]; exact vM)) iy
        exact m ⟨adj,iy,near.resolve_left yv,zy,eq.symm⟩
    have yu : y ≠ u := fun a => adj (a ▸ zy)
    rw [show pivot = h from if_neg adj,fixed y ne (fun m => adj m.1),prior yu]
    exact ch.symm
  have side (t y) (m : shift t) (hy : ¬loose G B.inside v y)
      (ny : y ≠ z) (ty : G.Adj t y) : d t ≠ d y := by
    obtain ⟨ch,prior⟩ := nearby bd mv old absent free same m.2.1 hy ty
    have tyColor : c y ≠ c u := fun eq => p ty (m.2.2.2.2.trans eq.symm)
    have no : ¬shift y := fun a => tyColor a.2.2.2.2
    have yu : y ≠ u := fun eq => tyColor (congrArg c eq)
    rw [dShift t m,fixed y ny no,prior yu]
    exact ch.symm
  have part : ∀ ⦃t y⦄, ¬loose G B.inside v t → ¬loose G B.inside v y →
      G.Adj t y → d t ≠ d y := by
    intro t y ht hy ty
    by_cases tz : t = z
    · subst t; exact cross y hy ty
    by_cases yz : y = z
    · subst y; exact Ne.symm (cross t ht (sg.symm ty))
    by_cases mt : shift t
    · exact side t y mt hy yz ty
    by_cases my : shift y
    · exact Ne.symm (side y t my ht tz (sg.symm ty))
    rw [fixed t tz mt,fixed y yz my]
    exact pg ty
  obtain ⟨e,pe,keep,within⟩ := Shadow.extend tree (cl.subset vM) boundary pg part moves
  refine ⟨e,pe,?_,?_,?_,within⟩
  · intro t ot
    have off := Bool.eq_false_iff.mp ot
    rw [keep t (fun m => off m.1)]
    exact fixed t (fun eq => off (eq.symm ▸ inside)) (fun m => off m.2.1)
  · intro t qt
    rw [keep t (fun m => m.2 (.inr (retained _ m.1 qt)))]
    by_cases m : shift t
    · have tu := unique t qt m.2.2.2.1 m.1 m.2.2.2.2
      exact (dShift t m).trans ((congrArg g tu).trans now).symm
    exact fixed t (fun eq => nqz (eq ▸ qt)) m
  · rw [← gz]
    apply KTreeGraph.LocalRepair.loses_one sg vz
    · rw [keep z (fun m => m.2 (.inr vz)),dZ,gz]
      unfold pivot
      split
      · exact (p qu).symm
      exact qh.symm
    · intro y vy yz
      rw [keep y (fun m => m.2 (.inr vy)),gz]
      by_cases m : shift y
      · rw [dShift y m]
        have neq : g y ≠ c q := by
          by_cases yu : y = u
          · rw [yu,now]; exact qh.symm
          rw [shiftOld y m yu]
          exact (p qu).symm
        exact iff_of_false qh.symm neq
      rw [fixed y yz m]

end KTreeGraph.Pivot
