import Extension

/-!
An executable witness search for small graphs, independent of the
k-tree bound. It visits a construction list in reverse, hence starts
on the initial clique when given the standard k-tree presentation.

The search stops at the first solution. It prunes edge conflicts as
vertices are assigned, and tries at most one as-yet unused colour.
A permutation argument justifies that symmetry reduction for arbitrary
vertex lists and palettes. Worst-case search time is exponential.
-/
namespace KTreeGraph

variable {G : Graph} {n : Nat} {c d : Coloring n}

namespace Witness

/-- A finite certificate check, using the given open neighbourhoods. -/
def check (G : Graph) (c : Coloring n) : Bool :=
  G.verts.all fun v =>
    (G.verts.all fun w => !G.edge v w || c v != c w) &&
      (List.finRange n).any fun a => decide (multiplicity G c v a % 2 = 1)

theorem check_iff (sg : Simple G) : check G c = true ↔ ProperOdd G c := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,List.mem_finRange,true_and]
  constructor
  · intro ok
    refine ⟨?_,fun v hv => (ok v hv).2⟩
    intro v w e
    have m := sg.ends e
    have okvw := (ok v m.1).1 w m.2.1
    change G.edge v w = true at e
    simpa [e] using okvw
  rintro ⟨pr,odd⟩ v hv
  refine ⟨?_,odd _ hv⟩
  intro w _
  cases e : G.edge v w
  · rfl
  simp [pr (show G.Adj v w from e)]

private def assign (c : Coloring n) (v : Nat) (a : Fin n) : Coloring n :=
  fun y => if y = v then a else c y

/-- A colour is admissible if it is already used or the next fresh
colour and does not agree with any previously assigned neighbour. -/
private def fits (G : Graph) (assigned : List Nat) (c : Coloring n)
    (fresh v : Nat) (a : Fin n) : Bool :=
  decide (a.val ≤ fresh) && assigned.all fun w => !G.edge v w || a != c w

private def search (G : Graph) (n : Nat) :
    List Nat → List Nat → Coloring n → Nat → Option (Coloring n)
  | [], _, c, _ => if check G c then some c else none
  | v :: rest, assigned, c, fresh =>
      (List.finRange n).findSome? fun a =>
        if fits G assigned c fresh v a then
          search G n rest (v :: assigned) (assign c v a) (max fresh (a.val+1))
        else none

private theorem search_sound (sg : Simple G) (todo assigned : List Nat) (fresh : Nat)
    (found : search G n todo assigned c fresh = some d) : ProperOdd G d := by
  induction todo generalizing assigned c fresh with
  | nil =>
    rw [search] at found
    split at found
    · rename_i good
      exact Option.some.inj found ▸ (check_iff sg).mp good
    contradiction
  | cons v rest ih =>
    rw [search] at found
    obtain ⟨_,a,_,_,res,_⟩ := List.findSome?_eq_some_iff.mp found
    split at res
    · exact ih _ _ res
    contradiction

/-- A new colour may be exchanged with the least unused colour,
preserving the assignment at all earlier vertices. -/
private theorem normalize (solution : ProperOdd G d) (v fresh : Nat) :
    ∃ e : Coloring n, ProperOdd G e ∧ (e v).val ≤ fresh ∧
      ∀ w, (d w).val < fresh → e w = d w := by
  by_cases old : (d v).val ≤ fresh
  · exact ⟨d,solution,old,fun _ _ => rfl⟩
  let a : Fin n := ⟨fresh,by have := (d v).isLt; omega⟩
  let σ := fun x : Fin n => if x = d v then a else if x = a then d v else x
  have neq : a ≠ d v := fun e => old (Nat.le_of_eq (congrArg Fin.val e.symm))
  have invol (x : Fin n) : σ (σ x) = x := by
    by_cases ex : x = d v
    · simp [σ,ex,neq]
    by_cases ea : x = a
    · simp [σ,ea,neq]
    simp [σ,ex,ea]
  let e := fun x => σ (d x)
  have perm : Renames G d e σ :=
    ⟨fun x y eq => (invol x).symm.trans ((congrArg σ eq).trans (invol y)),
     fun x => ⟨_,invol x⟩,fun _ _ => rfl⟩
  refine ⟨e,⟨fun _ _ edge eq => solution.1 edge (perm.1 eq),
    fun w m => (perm.oddAt w).mp (solution.2 w m)⟩,?_,?_⟩
  · simp [e,σ,a]
  intro w hw
  have nv : d w ≠ d v := by
    intro eq
    rw [eq] at hw
    exact old (Nat.le_of_lt hw)
  have na : d w ≠ a := fun eq => (Nat.ne_of_lt hw) (congrArg Fin.val eq)
  simp [e,σ,nv,na]

/-- Completeness invariant. A successful completion need only agree
with the partial assignment on the already visited vertices. -/
private theorem search_complete (sg : Simple G) (todo assigned : List Nat) (fresh : Nat)
    (cover : ∀ w ∈ G.verts, w ∈ assigned ∨ w ∈ todo)
    (solution : ProperOdd G d)
    (agree : ∀ w ∈ assigned, c w = d w ∧ (d w).val < fresh) :
    search G n todo assigned c fresh ≠ none := by
  induction todo generalizing assigned c d fresh with
  | nil =>
    have same (w : Nat) (m : w ∈ G.verts) : c w = d w :=
      (agree _ ((cover _ m).resolve_right (List.not_mem_nil))).1
    have perm : Renames G d c id := ⟨fun _ _ h => h, fun a => ⟨a,rfl⟩,
      fun w m => (same _ m).symm⟩
    have done : ProperOdd G c := by
      refine ⟨?_,fun w m => (perm.oddAt w).mp (solution.2 w m)⟩
      intro v w edge
      rw [same _ (sg.ends edge).1,same _ (sg.ends edge).2.1]
      exact solution.1 edge
    simp [search,(check_iff sg).mpr done]
  | cons v rest ih =>
    obtain ⟨e,good,small,keep⟩ := normalize solution v fresh
    have prior (w : Nat) (m : w ∈ assigned) : c w = e w ∧ (e w).val < fresh := by
      rw [keep _ (agree _ m).2]
      exact agree _ m
    have fitsE : fits G assigned c fresh v (e v) = true := by
      refine Bool.and_eq_true .. |>.mpr ⟨decide_eq_true small,List.all_eq_true.mpr ?_⟩
      intro w m
      rw [(prior _ m).1]
      cases eq : G.edge v w
      · rfl
      simp [good.1 (show G.Adj v w from eq)]
    intro fail
    rw [search] at fail
    have no := List.findSome?_eq_none_iff.mp fail (e v) (List.mem_finRange _)
    rw [if_pos fitsE] at no
    refine ih (v :: assigned) _ ?_ good ?_ no
    · intro w mw
      rcases cover w mw with m | m
      · exact .inl (.tail _ m)
      rcases List.mem_cons.mp m with eq | mem
      · exact .inl (List.mem_cons.mpr (.inl eq))
      exact .inr mem
    intro w mw
    by_cases eq : w = v
    · subst w
      exact ⟨by simp [assign],Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..)⟩
    obtain ⟨same,lt⟩ := prior _ ((List.mem_cons.mp mw).resolve_left eq)
    exact ⟨by simp [assign,eq,same],Nat.lt_of_lt_of_le lt (Nat.le_max_left ..)⟩

end Witness

/-- Return a verifiable proper odd colouring if one exists. Zero
colours cannot give a total colouring of the vertex-name type Nat. -/
def findOdd (G : Graph) (n : Nat) : Option (Coloring n) :=
  match n with
  | 0 => none
  | p+1 => Witness.search G (p+1) G.verts.reverse [] (fun _ => 0) 0

theorem findOdd_sound (sg : Simple G) (found : findOdd G n = some c) : ProperOdd G c := by
  cases n with
  | zero => contradiction
  | succ p => exact Witness.search_sound sg _ _ _ found

theorem findOdd_complete (sg : Simple G) (can : OddColorable G n) :
    ∃ c, findOdd G n = some c ∧ ProperOdd G c := by
  obtain ⟨d,good⟩ := can
  cases n with
  | zero => exact Fin.elim0 (d 0)
  | succ p =>
    have ok : findOdd G (p+1) ≠ none :=
      Witness.search_complete sg _ [] 0
        (fun _ m => .inr (List.mem_reverse.mpr m)) good (by simp)
    obtain ⟨c,found⟩ := Option.ne_none_iff_exists.mp ok
    exact ⟨c,found.symm,findOdd_sound sg found.symm⟩

theorem findOdd_none_iff (sg : Simple G) : findOdd G n = none ↔ ¬OddColorable G n := by
  constructor
  · intro none can
    obtain ⟨_,someC,_⟩ := findOdd_complete sg can
    rw [none] at someC
    contradiction
  intro no
  cases e : findOdd G n with
  | none => rfl
  | some c => exact (no ⟨c,findOdd_sound sg e⟩).elim

end KTreeGraph
