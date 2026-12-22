import Results
import Extension
import Reduction

/-!
Sharp odd colourings of finite k-trees. All graph and palette sizes below
are unbounded. The only input to the upper bound beyond the k-tree
hypothesis is positivity of k. Construction orders are immaterial.
-/
namespace KTreeGraph
variable {k : Nat} {G : Graph}

/-- Every finite k-tree has a proper odd colouring with at most k+2 colours. -/
theorem KTree.odd_k_plus_two (t : KTree k G) (pos : 0 < k) :
    OddColorable G (k+2) := by
  by_cases small : k ≤ 2
  · exact t.small pos small
  exact t.large (by omega)

/-- Uniform upper bound and an example attaining it, for each positive k. -/
theorem sharp_all (k : Nat) (pos : 0 < k) : SharpBound k :=
  ⟨fun _ t => t.odd_k_plus_two pos, Sharp.exampleGraph k, Sharp.exact_value k pos⟩

/-- Pick any proper (k+1)-colouring. A single failed vertex forces
exactly k+2 colours, with no extra upper-bound hypothesis. -/
theorem KTree.exact_test (t : KTree k G) (pos : 0 < k)
    {c : Coloring (k+1)} (p : Proper G c) :
    (Optimal G (k+1) ↔ AllOdd G c) ∧ (Optimal G (k+2) ↔ ¬ AllOdd G c) :=
  ⟨t.optimal_iff p,t.next_optimal_iff p (t.odd_k_plus_two pos)⟩

theorem KTree.dichotomy (t : KTree k G) (pos : 0 < k) :
    Optimal G (k+1) ∨ Optimal G (k+2) := by
  obtain ⟨c,p⟩ := t.canonical_exists
  by_cases good : AllOdd G c
  · exact .inl ((t.exact_test pos p).1.mpr good)
  exact .inr ((t.exact_test pos p).2.mpr good)

/-- The same bound for a vertex list in any order. -/
theorem IsKTree.odd_k_plus_two (t : IsKTree k G) (pos : 0 < k) :
    OddColorable G (k+2) := t.transfer (sharp_all k pos).1

theorem IsKTree.exact_test (t : IsKTree k G) (pos : 0 < k)
    {c : Coloring (k+1)} (p : Proper G c) :
    (Optimal G (k+1) ↔ AllOdd G c) ∧ (Optimal G (k+2) ↔ ¬ AllOdd G c) := by
  obtain ⟨H,t,perm,same⟩ := t
  have eq (m) : Optimal G m ↔ Optimal H m := by
    simp only [Optimal,oddColorable_perm perm same]
  have good : AllOdd G c ↔ AllOdd H c := by
    have count (v : Nat) (i : Fin (k+1)) : multiplicity G c v i = multiplicity H c v i := by
      unfold multiplicity
      rw [same]
      exact List.Perm.countP_eq _ perm
    simp only [AllOdd,OddAt,perm.mem_iff,count]
  rw [good,eq,eq]
  exact t.exact_test pos (c := c) (by simpa only [Proper,Graph.Adj,← same] using p)

/-- Explicit statement independent of the order of the vertex list. -/
theorem sharp_unordered (k : Nat) (pos : 0 < k) :
    (∀ G, IsKTree k G → OddColorable G (k+2)) ∧
      ∃ G, IsKTree k G ∧ Optimal G (k+2) := by
  obtain ⟨G,t,m⟩ := (sharp_all k pos).2
  exact ⟨fun _ h => h.odd_k_plus_two pos,G,⟨G,t,.refl _,rfl⟩,m⟩
end KTreeGraph
