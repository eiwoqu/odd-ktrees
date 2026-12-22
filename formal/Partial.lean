import Composition
import Tree

/-!
Section 4, in graph variables. A surviving coordinate certificate forbids
a later exception when the next face adds a single seat to the intersection.
-/
namespace KTreeGraph.Partial

open Separator Composition Blockers
variable {G : Graph} {n : Nat} {T : List Nat} {c : Coloring n}
  {a d : Nat} {R : Nat → Bool} {h : Fin n}

/-- Local form of a witness on a segment. The only neighbours of u which
need not also see z are in the region where its colour is absent. -/
theorem retained (s : Simple G) (p : Proper G c) {u z : Nat} (adj : G.Adj u z)
    (geometry : ∀ w, G.Adj u w → w ≠ z → R w = true ∨ G.Adj z w)
    (absent : ∀ w, R w = true → c w ≠ c z) : OddAt G c u := by
  apply s.oddAt_of_unique adj
  intro w ew eq
  apply Classical.byContradiction
  intro ne
  rcases geometry w ew ne with m | edge
  · exact absent w m eq
  exact p edge eq.symm

def Marks (G : Graph) (c : Coloring n) (T : List Nat) (π f : Nat → Nat) :=
  Matching T (T.map fun v => (c v).val) π f ∧
  ∀ v ∈ T, row G c v (π v) = true

/-- Once the trials against T all fail, changing the colour of a in R
retains a permutation of witnesses on the actual vertices of T. -/
theorem preserve (s : Simple G) (p : Proper G c) (q : Clique G T)
    (absent : ∀ v ∈ T, c v ≠ h)
    (good : goodOn G c T) (clear : Clear G c R h)
    (fixed : ∀ v ∈ T, R v = false)
    (failed : ∀ u ∈ T, ∃ v ∈ T, ¬OddAt G (replace c R (c u).val h) v)
    (extra : ∀ v ∈ T, c v ≠ c a) (ah : c a ≠ h) :
    let e := replace c R (c a).val h
    Proper G e ∧ (∀ w, R w = true → e w ≠ c a) ∧
    goodOn G e T ∧ ∃ π f, Marks G e T π f := by
  obtain ⟨π,f,mat,old⟩ := blocked_clique q p absent good failed
  let e := replace c R (c a).val h
  have marks (v : Nat) (hv : v ∈ T) : row G e v (π v) = true := by
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (mat.image v hv)
    have nh : π v ≠ h.val := fun he => absent u hu (Fin.ext (eq.trans he))
    have na : π v ≠ (c a).val := fun he => extra u hu (Fin.ext (eq.trans he))
    unfold e
    rw [replacement_row, untouched _ _ nh na, (old v hv).2.1, pair_last nh]
  have same : (T.map fun v => (e v).val) = T.map fun v => (c v).val := by
    apply List.map_congr_left
    intro v hv
    exact congrArg Fin.val (outside (fixed v hv))
  refine ⟨proper_replace s p clear _, ?_, fun v hv => odd_iff.mpr (witnessed (marks v hv)),
    π, f, ?_, marks⟩
  · intro w hw eq
    exact omitted (c := c) (x := (c a).val) (h := h) hw
      (fun ne => ah (Fin.ext ne.symm)) (congrArg Fin.val eq)
  · rw [same]; exact mat

/-- This implication is valid even if later corrections have changed
colours away from T or changed its nonmarked row coordinates. -/
theorem one_extra (s : Zone G) (p : Proper G c)
    (q : Clique G (d :: T)) (good : goodOn G c (d :: T))
    (shape : ∀ b, s.full = some b → b.face = d :: T)
    {π f : Nat → Nat} (marks : Marks G c T π f) :
    ¬exceptional s c h := by
  rintro ⟨b,hb,_,absent,_,failed,_⟩
  rw [shape b hb] at absent failed
  obtain ⟨σ,g,mat,eq⟩ := blocked_clique q p absent good failed
  have restrict (v : Nat) (hv : v ∈ T) : π v = σ v := by
    have bit := marks.2 v hv
    rw [(eq v (.tail _ hv)).2.1] at bit
    obtain ⟨u,hu,he⟩ := List.mem_map.mp (marks.1.image v hv)
    exact (pair_mem bit).resolve_left
      (fun e => absent u (.tail _ hu) (Fin.ext (he.trans e)))
  obtain ⟨u,hu,e⟩ := List.mem_map.mp (mat.image d (.head _))
  rcases List.mem_cons.mp hu with du | m
  · exact (eq d (.head _)).1 (du ▸ e.symm)
  let x := (c u).val
  have mem : x ∈ T.map (fun v => (c v).val) := List.mem_map.mpr ⟨u,m,rfl⟩
  have it := marks.1.preimage _ mem
  have clash : σ (f x) = σ d := (restrict _ it).symm.trans ((marks.1.right x mem).trans e)
  have fd := mat.injective (.tail _ it) (.head _) clash
  exact (List.nodup_cons.mp q.nodup).1 (fd ▸ it)

end KTreeGraph.Partial
