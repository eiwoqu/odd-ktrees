import Exact
import Witness

/-!
An executable optimal colouring with an exhaustive fallback.
This code is intended for small test cases. Its resource use is
independent of the complexity argument in the paper.
-/
namespace KTreeGraph
variable {G : Graph} {k : Nat}

def optimalColoring (G : Graph) (k : Nat) : Option (Σ n, Coloring n) :=
  let c := (Greedy.paint G k G.verts.length G.verts).color
  if rowsPass G c then some ⟨k+1,c⟩
  else (findOdd G (k+2)).map fun d => ⟨k+2,d⟩

theorem IsKTree.solver_correct (t : IsKTree k G) (pos : 0 < k) :
    ∃ c : Coloring (oddValue G k),
      optimalColoring G k = some ⟨oddValue G k,c⟩ ∧
      ProperOdd G c ∧ Optimal G (oddValue G k) := by
  have best := t.oddValue_correct pos
  cases h : rowsPass G (Greedy.paint G k G.verts.length G.verts).color
  · obtain ⟨c,hit,ok⟩ := findOdd_complete t.simple (t.odd_k_plus_two pos)
    rw [show oddValue G k = k+2 by simp [oddValue,h]] at best ⊢
    exact ⟨c,by simp [optimalColoring,h,hit],ok,best⟩
  rw [show oddValue G k = k+1 by simp [oddValue,h]] at best ⊢
  exact ⟨greedy G k,by simp [optimalColoring,h,greedy],⟨t.greedy_proper,(rowsPass_iff _ _).mp h⟩,best⟩

end KTreeGraph
