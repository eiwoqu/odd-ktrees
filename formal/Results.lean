import Root
import Arms
import TwoTree
import Face
import Auxiliary
import Local
import Partial
import Incidence
import FullBag
import SeparatorSwap

/-!
Graph-level results, with the usual convention k ≥ 1.
There is no unrestricted upper bound for general k in this file.
-/
namespace KTreeGraph

theorem KTree.small {k : Nat} {G : Graph} (tree : KTree k G)
    (pos : 0 < k) (small : k ≤ 2) : OddColorable G (k+2) := by
  have alt : k = 1 ∨ k = 2 := by omega
  rcases alt with rfl | rfl
  · exact tree.odd_three
  · exact tree.odd_four

namespace Sharp

private theorem universal {k : Nat} {xs : List Nat} (sub : xs ⊆ List.range k) :
    k ∈ (build k xs).verts ∧
    ∀ x ∈ (build k xs).verts, x ≠ k → (build k xs).Adj k x := by
  induction xs with
  | nil =>
    have m : k ∈ List.range (k+1) := List.mem_range.mpr (by omega)
    exact ⟨m, fun _ hx ne => complete_adj.mpr ⟨m,hx,ne.symm⟩⟩
  | cons y ys ih =>
    obtain ⟨m,p⟩ := ih (fun _ h => sub (.tail _ h))
    refine ⟨.tail _ m, ?_⟩
    intro x hx ne
    rcases List.mem_cons.mp hx with e | old
    · have lt := List.mem_range.mp (sub (List.mem_cons_self (a := y) (l := ys)))
      have kface := List.nodup_range.mem_erase_iff.mpr
        (show k ≠ y ∧ k ∈ List.range (k+1) from ⟨by omega,List.mem_range.mpr (by omega)⟩)
      exact attach_adj.mpr (.inr (.inr ⟨e,kface⟩))
    · exact attach_adj.mpr (.inl (p x old ne))

/-- For every parameter the specified example has EXACT optimum k+2.
This includes a matching upper bound without assuming the conjecture. -/
theorem exact_value (k : Nat) (positive : 0 < k) :
    KTree k (exampleGraph k) ∧ Optimal (exampleGraph k) (k+2) := by
  obtain ⟨m,p⟩ := universal (k := k) (xs := List.range k) (fun _ h => h)
  exact ⟨tree k, (tree k).odd_universal positive m p, lower k⟩

end Sharp

def SharpBound (k : Nat) :=
  (∀ G, KTree k G → OddColorable G (k+2)) ∧
    (∃ G, KTree k G ∧ Optimal G (k+2))

theorem sharp_one : SharpBound 1 :=
  ⟨fun _ t => t.odd_three, Sharp.exampleGraph 1, Sharp.exact_value 1 (by decide)⟩

theorem sharp_two : SharpBound 2 :=
  ⟨fun _ t => t.odd_four, Sharp.exampleGraph 2, Sharp.exact_value 2 (by decide)⟩

end KTreeGraph
