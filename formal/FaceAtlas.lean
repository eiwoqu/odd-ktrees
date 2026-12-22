import Depth
import Orientation
import FaceStep

/-!
Realizing the §3 geometry on the bag-face incidence tree. An arbitrary
direction with no full descriptor is either empty or ends at a face
with at least two outgoing bags.
-/
namespace KTreeGraph.Incidence
open Composition

variable {k n : Nat} {G : Graph} {B F : List Node} {i : Direction}
  {c : Coloring n} {M : List Nat} {p u : Node}

private theorem attach_unique {α : Type} {L : List α} (nd : L.Nodup) :
    L.attach.Nodup := by
  have val : (L.attach.map Subtype.val).Nodup := by simpa using nd
  exact (List.pairwise_map.mp val).imp fun ne eq => ne (congrArg Subtype.val eq)

private theorem many {α : Type} {L : List α} (live : ∃ x, x ∈ L)
    (multi : ∀ a ∈ L, ¬∀ x ∈ L, x = a) : 2 ≤ L.length := by
  cases L with
  | nil => simp at live
  | cons a L =>
    cases L with
    | nil => exact (multi a (.head _) (fun x hx => List.mem_singleton.mp hx)).elim
    | cons b t => simp

/-- In a direction leaving a face there is always a first new vertex. -/
private theorem begin_bag (A : Atlas k G B F) (face : node M ∈ F)
    (e : Link B F (node M) u) :
    ∃ x, Inside B F (node M) u x ∧ ∀ y ∈ M, G.Adj y x := by
  obtain ⟨hb,inc⟩ := A.face_out face e
  obtain ⟨x,hx,off,_⟩ := A.omission face hb inc
  refine ⟨x,.at_node e hx off,?_⟩
  intro y hy
  obtain ⟨s,cl,_,eq⟩ := A.bags _ hb
  have uy := inc (show node M y from hy)
  rw [eq] at hx uy
  exact cl.pair uy hx (fun a => off (a ▸ hy))

private theorem has_child (A : Atlas k G B F) (face : node M ∈ F)
    (e : Link B F (node M) u) (ne : u ≠ p) :
    (M,u) ∈ children B F M p := by
  obtain ⟨x,hx,_⟩ := begin_bag A face e
  exact mem_children.mpr ⟨rfl,ne,x,hx⟩

private theorem leaf_step (A : Atlas k G B F) (tree : KTree k G)
    (ready : Ready (A.branch tree i) c)
    (empty : ¬∃ x, (A.branch tree i).inside x = true) :
    Nonempty (Step (A.branch tree) (rank B F) i c) := by
  refine ⟨⟨c,i.1,[],ready.1,fun _ _ => rfl,by simp,by simp [Apart],
    by simp,by simp,ready.2.1,?_,by trivial⟩⟩
  intro x hx _
  exact ready.2.1 x (hx.resolve_right (fun h => empty ⟨x,h⟩))

private theorem branching (A : Atlas k G B F) (tree : KTree k G)
    (hf : (A.branch tree i).full = none) (e : Link B F (node i.1) i.2)
    (face : node M ∈ F) (eq : node M = i.2)
    (live : ∃ j, j ∈ children B F M (node i.1)) :
    2 ≤ (children B F M (node i.1)).length := by
  apply many live
  intro j hj only
  have hfwd := child_link hj
  rw [eq] at hfwd
  have endpt : FullEnd B F (node i.1) i.2 j.2 := by
    refine ⟨e,.inr ⟨eq ▸ face,hfwd,(mem_children.mp hj).2.1,?_⟩⟩
    intro u eu ne
    rw [← eq] at eu
    exact congrArg Prod.snd (only _ (has_child A face eu ne))
  obtain ⟨d,hd,_⟩ := A.descriptor_some endpt
  change descriptor k G B F (node i.1) i.2 = none at hf
  rw [hf] at hd
  contradiction

/-- The no-descriptor part of the recursive step, including empty
directions. Only membership in the incoming boundary list is used. -/
theorem Atlas.face_step (A : Atlas k G B F) (tree : KTree k G) (hk : 3 ≤ k)
    (hf : (A.branch tree i).full = none) (ready : Ready (A.branch tree i) c) :
    Nonempty (Step (A.branch tree) (rank B F) i c) := by
  by_cases live : ∃ x, (A.branch tree i).inside x = true
  · obtain ⟨x,hx⟩ := live
    have inner := (A.branch_iff tree).mp hx
    have e := inner.first
    have hfwd : i.2 ∈ F ∧ incl i.2 (node i.1) := by
      rcases e with hp | hp
      · have endpoint : FullEnd B F (node i.1) i.2 i.2 := ⟨.inl hp,.inl ⟨hp.1,rfl⟩⟩
        obtain ⟨d,hd,_⟩ := A.descriptor_some endpoint
        change descriptor k G B F (node i.1) i.2 = none at hf
        rw [hf] at hd
        contradiction
      exact ⟨hp.1,hp.2.2⟩
    obtain ⟨M,cl,len,eq⟩ := A.faces _ hfwd.1
    have face : node M ∈ F := eq ▸ hfwd.1
    let L := children B F M (node i.1)
    have split (v : Nat) : (A.branch tree i).inside v = true ↔
        covers (A.branch tree) L v := by
      rw [A.branch_iff tree,A.inside_split e]
      unfold L
      rw [A.cover_children tree,← eq]
      exact ⟨fun h => h.resolve_left (fun bad => bad.2 (hfwd.2 bad.1)),Or.inr⟩
    have size : 2 ≤ L.length := by
      obtain ⟨j,hj,_⟩ := (split x).mp hx
      exact branching A tree hf e face eq.symm ⟨j,hj⟩
    let J : FaceSplit.Branches {j // j ∈ L} :=
      ⟨L.attach,attach_unique (A.children_nodup M _),List.mem_attach L,
        by rw [List.length_attach]; exact size⟩
    obtain ⟨d,ord⟩ := tree.birth_order cl
    apply FaceStep.step (J := J) (child := Subtype.val) (M := M) (depth := d) _ tree.simple ready
    refine ⟨cl,List.exists_mem_of_length_pos (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro v hv
      apply hfwd.2
      rw [eq]
      exact hv
    · intro j
      exact (mem_children.mp j.property).1
    · intro j b hb v hv
      have spec := A.branch_full tree hb
      have link := child_link j.property
      change node b.face v
      rw [spec.first,(mem_children.mp j.property).1,first_left (A.face_out face link).2]
      exact hv
    · intro j
      exact A.child_smaller e eq.symm j.property
    · intro j l ne
      exact A.child_separate tree j.property l.property (fun h => ne (Subtype.ext h))
    · intro v
      rw [split]
      exact ⟨fun ⟨j,hj,m⟩ => ⟨⟨j,hj⟩,m⟩,fun ⟨j,m⟩ => ⟨j.val,j.property,m⟩⟩
    · intro j
      obtain ⟨v,m,adj⟩ := begin_bag A face (child_link j.property)
      refine ⟨v,?_,adj⟩
      rw [A.branch_iff tree,(mem_children.mp j.property).1]
      exact m
    · intro v mv
      have hv := (A.branch_iff tree).mp mv
      apply ord.root v (A.inside_mem hv)
      intro m
      apply hv.1
      apply hfwd.2
      rw [eq]
      exact m
    · exact fun _ _ _ edge => ord.strict edge
    · exact fun _ _ _ _ a b => ord.earlier a b
  exact leaf_step A tree ready live

end KTreeGraph.Incidence
