import Graph

/-!
The graph representation stores a list of vertex names. A construction
witness lists the most recently attached vertex first. Reordering the
list leaves the open-neighbourhood multiplicities unchanged. The graph
may therefore be presented in any vertex order with the same edge map.
-/
namespace KTreeGraph

variable {k n : Nat} {G H : Graph}

/-- For positive k every vertex has a neighbour, including in the
initial clique. Thus requiring an odd witness on every listed vertex
agrees with the convention that only nonisolated vertices need one. -/
theorem KTree.no_isolated (t : KTree k G) (hk : 0 < k) :
    ∀ x ∈ G.verts, ∃ y, G.Adj x y := by
  induction t with
  | @base s nd size =>
    intro x hx
    apply Classical.byContradiction
    intro no
    have sub : s ⊆ [x] := by
      intro y hy
      have eq : x = y := Classical.byContradiction fun ne =>
        no ⟨y, complete_adj.mpr ⟨hx,hy,ne⟩⟩
      simp [eq]
    have le := nd.length_le_of_subset sub
    simp only [List.length_cons,List.length_nil] at le
    omega
  | @step G v s _ _ _ size ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < s.length by omega)
      exact ⟨y, attach_adj.mpr (.inr (.inl ⟨rfl,hy⟩))⟩
    obtain ⟨y,e⟩ := ih x m
    exact ⟨y,attach_adj.mpr (.inl e)⟩

/-- The same colouring works in both presentations, for any palette. -/
theorem oddColorable_perm (perm : G.verts.Perm H.verts) (same : G.edge = H.edge) :
    OddColorable G n ↔ OddColorable H n := by
  have count (c : Coloring n) (v : Nat) (i : Fin n) :
      multiplicity G c v i = multiplicity H c v i := by
    unfold multiplicity
    rw [same]
    exact List.Perm.countP_eq _ perm
  simp only [OddColorable,ProperOdd,AllOdd,OddAt,Proper,Graph.Adj,same,perm.mem_iff,count]

/-- A finite k-tree whose vertex list may be in arbitrary order.
Vertex names and the full edge predicate are unchanged. -/
def IsKTree (k : Nat) (G : Graph) : Prop :=
  ∃ H, KTree k H ∧ G.verts.Perm H.verts ∧ G.edge = H.edge

/-- Transport any uniform palette bound from construction witnesses to
all vertex-list presentations. No particular bound is used here. -/
theorem IsKTree.transfer (t : IsKTree k G)
    (upper : ∀ H, KTree k H → OddColorable H n) : OddColorable G n := by
  obtain ⟨H,tree,perm,same⟩ := t
  exact (oddColorable_perm perm same).mpr (upper H tree)

end KTreeGraph
