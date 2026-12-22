import Blockers
import Graph

/-!
Local steps in R286 §§4–5. The two-board decision uses the same Row,
change and Blocked as Blockers. The local swap uses the actual finite
graph, colouring and multiplicities of Graph.
-/

namespace LocalRepair

open Blockers

def unitBit (t : Nat) : Row := fun y => decide (y = t)
def add (r z : Row) : Row := fun y => r y ^^ z y
def fill (r : Row) (t : Nat) := add r (unitBit t)

theorem fill_zero {r : Row} {i : Nat} : fill r i = zero ↔ r = unitBit i := by
  constructor
  · intro e
    funext y
    have hy := congrFun e y
    simpa [fill, add, zero] using hy
  · intro e
    funext y
    simp [e, fill, add, zero]

/-- Equality of two unordered pairs, allowing either ordering on the right. -/
def SamePair (i j b d : Nat) : Prop :=
  (i = b ∧ j = d) ∨ (i = d ∧ j = b)

private theorem same_of_unit {i j b d : Nat} {e : Bool}
    (ij : i ≠ j) (he : change (unitBit i) b d e = unitBit j) :
    SamePair i j b d := by
  have hi := congrFun he i
  have hj := congrFun he j
  cases e
  · simp [change, unitBit, ij] at hi
  have ai : pair b d i = true := by simpa [change,unitBit,ij] using hi
  have aj : pair b d j = true := by simpa [change,unitBit,ij.symm] using hj
  rcases pair_mem ai with ib | id <;> rcases pair_mem aj with jb | jd
  · exact (ij (ib.trans jb.symm)).elim
  · exact .inl ⟨ib,jd⟩
  · exact .inr ⟨id,jb⟩
  · exact (ij (id.trans jd.symm)).elim

/-- The last a-neighbour has the same two candidates in both boards.
A common choice exists even if one of the partial rows is zero. -/
theorem common_choice (A : Row) (e : Bool) {i j b d : Nat}
    (ij : i ≠ j) (different : ¬ SamePair i j b d) :
    ∃ t ∈ [i,j], fill A t ≠ zero ∧ fill (change A b d e) t ≠ zero := by
  have rule (x y : Nat) (xy : x ≠ y) (diff : ¬ SamePair x y b d)
      (hx : fill A x = zero) (hy : fill (change A b d e) y = zero) : False := by
    have h := fill_zero.mp hy
    rw [fill_zero.mp hx] at h
    exact diff (same_of_unit xy h)
  have distinct (r : Row) (hi : fill r i = zero) (hj : fill r j = zero) : False := by
    have ee := (fill_zero.mp hi).symm.trans (fill_zero.mp hj)
    have g := congrFun ee i
    simp [unitBit, ij] at g
  by_cases hi : fill A i = zero
  · exact ⟨j, by simp, distinct _ hi, rule _ _ ij different hi⟩
  by_cases hi' : fill (change A b d e) i = zero
  · have rev : ¬ SamePair j i b d := by
      intro hr
      exact different (hr.elim (fun z => .inr ⟨z.2,z.1⟩) (fun z => .inl ⟨z.2,z.1⟩))
    exact ⟨j, by simp, fun hj => rule _ _ ij.symm rev hj hi', distinct _ hi'⟩
  exact ⟨i, by simp, hi, hi'⟩

/-- The original B rows plus the common auxiliary refill delta. The parent
side is transposed in board true. Its effect on each row is optional. -/
def boardRows (H : Table) (delta : Nat → Table) (e : Nat → Bool)
    (b d t : Nat) (board : Bool) (v : Nat) : Row :=
  change (add (H v) (delta t v)) b d (board && e v)

/-- End of §4. b denotes β, d the colour of the incoming vertex, s the
omitted seat. The geometric inputs are an odd parent-side toggle at v,
a common refill avoiding s, and a last pair different from {β,d}.
The chosen board excludes *every* blocking table for the next branch. -/
theorem clear_next {B : List Nat} {H : Table} {delta : Nat → Table} {e : Nat → Bool}
    {i j b d s v : Nat} (nd : B.Nodup) (hv : v ∈ B) (hd : d ∈ B)
    (out : b ∉ B) (miss : s ∉ B) (sb : s ≠ b)
    (ij : i ≠ j) (diff : ¬ SamePair i j b d)
    (seen : ∀ w ∈ B, H w s = true)
    (common : ∀ t ∈ [i,j], ∀ w ∈ B, delta t w s = false)
    (flip : e v = true) (A : Row) (ea : Bool) :
    ∃ t ∈ [i,j], (fill A t ≠ zero ∧ fill (change A b d ea) t ≠ zero) ∧
      ∃ board, let R := boardRows H delta e b d t board
               (∀ w ∈ B, R w s = true ∧ R w ≠ zero) ∧
               R v b = true ∧ (∀ y ∈ B, R v ≠ pair s y) ∧
               ∀ D : Table, ¬ Blocked B B R D s := by
  obtain ⟨t,ht,u⟩ := common_choice A ea ij diff
  have sd : s ≠ d := fun h => miss (h.symm ▸ hd)
  have bd : b ≠ d := fun h => out (h.symm ▸ hd)
  obtain ⟨m,hm⟩ : ∃ m, boardRows H delta e b d t m v b = true := by
    cases hh : add (H v) (delta t v) b with
    | false => exact ⟨true, by simp [boardRows, flip, change, hh, pair_first bd]⟩
    | true => exact ⟨false, by simpa [boardRows,change]⟩
  let R := boardRows H delta e b d t m
  have fixed (w : Nat) (hw : w ∈ B) : R w s = true := by
    unfold R boardRows
    rw [untouched _ _ sb sd]
    simp [add,seen w hw, common t ht w hw]
  have nz (w : Nat) (hw : w ∈ B) : R w ≠ zero := witnessed (fixed w hw)
  have no (y : Nat) (hy : y ∈ B) : R v ≠ pair s y := by
    intro eq
    have by' : b ≠ y := fun h => out (h.symm ▸ hy)
    change R v b = true at hm
    rw [eq, pair_other sb.symm by'] at hm
    contradiction
  refine ⟨t,ht,u,m,fun w hw => ⟨fixed w hw,nz w hw⟩,hm,no,?_⟩
  intro D bad
  obtain ⟨π,_,match',g⟩ := blocker_matching nd rfl nz bad
  exact no _ (match'.image _ hv) (g _ hv).2

end LocalRepair

namespace KTreeGraph.LocalRepair

variable {n k : Nat} {G : Graph} {c c' : Coloring n} {S : Nat → Bool}
  {x h : Fin n} {q u : Nat}

def trans (x h i : Fin n) : Fin n := if i = x then h else if i = h then x else i

theorem trans_twice (x h i : Fin n) : trans x h (trans x h i) = i := by
  by_cases ix : i = x
  · subst i
    by_cases xh : x = h
    · simp [trans,xh]
    simp [trans,Ne.symm xh]
  by_cases ih : i = h
  · subst i; simp [trans,ix]
  simp [trans,ix,ih]

theorem trans_injective (x h : Fin n) : Function.Injective (trans x h) := by
  intro a b e
  exact (trans_twice x h a).symm.trans
    ((congrArg (trans x h) e).trans (trans_twice x h b))

def swapped (c : Coloring n) (S : Nat → Bool) (x h : Fin n) : Coloring n :=
  fun y => if S y then trans x h (c y) else c y

theorem swapped_away {i : Fin n} (ix : i ≠ x) (ih : i ≠ h) (y : Nat) :
    swapped c S x h y = i ↔ c y = i := by
  have fixed : trans x h i = i := by simp [trans,ix,ih]
  cases e : S y
  · simp [swapped,e]
  simp only [swapped,e,if_true]
  exact ⟨fun eq => trans_injective x h (eq.trans fixed.symm),
    fun eq => (congrArg (trans x h) eq).trans fixed⟩

/-- S contains u and the exit subtrees. At u only h needs to be
excluded on the outside. For an exit subtree the outside endpoint
of a cut edge must avoid both colours. -/
structure Exit (G : Graph) (c : Coloring n) (S : Nat → Bool)
    (u : Nat) (h : Fin n) : Prop where
  chosen : S u = true
  boundary : ∀ y z, G.Adj y z → S y = true → S z = false →
    c z ≠ h ∧ (y ≠ u → c z ≠ c u)

theorem Exit.proper (cut : Exit G c S u h) (sg : Simple G) (p : Proper G c) :
    Proper G (swapped c S (c u) h) := by
  have across (y z : Nat) (e : G.Adj y z) (hy : S y = true) (hz : S z = false) :
      trans (c u) h (c y) ≠ c z := by
    obtain ⟨zh,zu⟩ := cut.boundary y z e hy hz
    have ne : c z ≠ c u := by
      by_cases yy : y = u
      · subst y; exact (p e).symm
      exact zu yy
    have fixed : trans (c u) h (c z) = c z := by simp [trans,ne,zh]
    exact fun eq => p e (trans_injective _ _ (eq.trans fixed.symm))
  intro y z e
  cases hy : S y <;> cases hz : S z <;> simp only [swapped,hy,hz,Bool.false_eq_true,
    if_false,if_true]
  · exact p e
  · exact (across z y (sg.symm e) hz hy).symm
  · exact across y z e hy hz
  · exact fun eq => p e (trans_injective _ _ eq)

/-- Multiplicity changes by exactly one when the indicated neighbour
loses its old colour and no other neighbour gains or loses that colour. -/
theorem loses_one (sg : Simple G) (qu : G.Adj q u) (changed : c' u ≠ c u)
    (same : ∀ y, G.Adj q y → y ≠ u → (c' y = c u ↔ c y = c u)) :
    multiplicity G c q (c u) = multiplicity G c' q (c u) + 1 := by
  have perm := List.perm_cons_erase (sg.ends qu).2.1
  have rest : (G.verts.erase u).countP (fun y => G.edge q y && (c y == c u)) =
      (G.verts.erase u).countP (fun y => G.edge q y && (c' y == c u)) := by
    apply List.countP_congr
    intro y hy
    simp only [Bool.and_eq_true,beq_iff_eq]
    exact and_congr_right fun e => (same y e (sg.nodup.mem_erase_iff.mp hy).1).symm
  unfold multiplicity
  rw [List.Perm.countP_eq _ perm, List.Perm.countP_eq
    (fun y => G.edge q y && (c' y == c u)) perm, List.countP_cons, List.countP_cons, rest]
  change G.edge q u = true at qu
  simp [qu,changed]

theorem multiplicity_preserved {i : Fin n} {v : Nat}
    (same : ∀ y, G.Adj v y → (c' y = i ↔ c y = i)) :
    multiplicity G c' v i = multiplicity G c v i := by
  apply List.countP_congr
  intro y _
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact and_congr_right fun e => same y e

/-- A graph-level version of the first local move in §5. The input c is
the board after removing d. W v is the old designated odd colour π(v).
The condition on W v = c u says exactly that its blocker does not see u.
For the second local move this applies to T with the one endangered seat
removed. The last clause preserves every missing colour away from {x,h}. -/
theorem escape_local_swap (sg : Simple G) (p : Proper G c) (cut : Exit G c S u h)
    (xh : c u ≠ h) (qu : G.Adj q u)
    (onlyU : ∀ y, G.Adj q y → S y = true → y = u)
    (even : multiplicity G c q (c u) % 2 = 0)
    (T : List Nat) (W : Coloring n)
    (old : ∀ v ∈ T, multiplicity G c v (W v) % 2 = 1)
    (wh : ∀ v ∈ T, W v ≠ h)
    (avoid : ∀ v ∈ T, W v = c u → ¬ G.Adj v u)
    (touch : ∀ v ∈ T, ∀ y, G.Adj v y → S y = true → G.Adj v u) :
    let d := swapped c S (c u) h
    Proper G d ∧ d u = h ∧ (∀ y, S y = false → d y = c y) ∧
      multiplicity G c q (c u) = multiplicity G d q (c u) + 1 ∧ OddAt G d q ∧
      (∀ v ∈ T, multiplicity G d v (W v) = multiplicity G c v (W v) ∧ OddAt G d v) ∧
      (∀ i, i ≠ c u → i ≠ h → ∀ y, d y = i ↔ c y = i) := by
  let d := swapped c S (c u) h
  have new : d u = h := by simp [d,swapped,cut.chosen,trans]
  have fixed (y : Nat) (hy : S y = false) : d y = c y := by simp [d,swapped,hy]
  have lost : multiplicity G c q (c u) = multiplicity G d q (c u) + 1 := by
    apply loses_one sg qu (fun e => xh (e.symm.trans new))
    intro y ey ne
    have hs : S y = false := Bool.eq_false_iff.mpr fun he => ne (onlyU y ey he)
    rw [fixed _ hs]
  have odd : OddAt G d q := by
    refine ⟨c u,?_⟩
    omega
  refine ⟨cut.proper sg p,new,fixed,lost,odd,?_,fun _ ix ih y => swapped_away ix ih y⟩
  intro v hv
  have unchanged : multiplicity G d v (W v) = multiplicity G c v (W v) := by
    apply multiplicity_preserved
    intro y ey
    by_cases he : W v = c u
    · have hs : S y = false := Bool.eq_false_iff.mpr fun hy =>
        avoid v hv he (touch v hv y ey hy)
      rw [fixed y hs]
    exact swapped_away he (wh v hv) y
  exact ⟨unchanged, W v, by rw [unchanged,old v hv]⟩

/-- Recolour only within the designated palette. Both membership and the
literal colour of vertices outside the palette are preserved. -/
def Within (W : List (Fin n)) (a b : Fin n) : Prop :=
  (b ∈ W ↔ a ∈ W) ∧ (a ∉ W → b = a)

theorem Within.away {W : List (Fin n)} {a b i : Fin n}
    (r : Within W a b) (hi : i ∉ W) : b = i ↔ a = i := by
  constructor
  · intro bi
    have out : a ∉ W := fun h => hi (bi ▸ r.1.mpr h)
    exact (r.2 out).symm.trans bi
  · intro ai
    exact (r.2 (fun h => hi (ai ▸ h))).trans ai

/-- If y was legal on the old face, the new face still has a legal colour
in the same class. This is the counting step for the group {d,h,x}.
It holds for arbitrary finite groups of colours. -/
theorem face_room {W : List (Fin n)} {F : List Nat} {y : Fin n}
    (nw : W.Nodup) (nd : (F.map c).Nodup) (free : y ∉ F.map c)
    (classes : ∀ v ∈ F, Within W (c v) (c' v)) :
    ∃ z, Within W y z ∧ z ∉ F.map c' := by
  by_cases hy : y ∈ W
  · let keep : Fin n → Bool := fun a => decide (a ∈ W)
    have same : ((F.map c).filter keep).length = ((F.map c').filter keep).length := by
      rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
      apply congrArg List.length
      apply List.filter_congr
      intro v hv
      simp [Function.comp,keep,(classes v hv).1]
    have old : (y :: (F.map c).filter keep).Nodup :=
      List.nodup_cons.mpr ⟨fun h => free (List.mem_filter.mp h).1,nd.sublist List.filter_sublist⟩
    have sub : y :: (F.map c).filter keep ⊆ W := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hm
      · exact hy
      · exact of_decide_eq_true (List.mem_filter.mp hm).2
    have le := old.length_le_of_subset sub
    apply Classical.byContradiction
    intro no
    have cover : W ⊆ (F.map c').filter keep := by
      intro i hi
      refine List.mem_filter.mpr ⟨?_,decide_eq_true hi⟩
      exact Classical.byContradiction fun missing =>
        no ⟨i, ⟨iff_of_true hi hy,fun h => (h hy).elim⟩, missing⟩
    have le' := nw.length_le_of_subset cover
    rw [List.length_cons,same] at le
    omega
  · refine ⟨y, ⟨Iff.rfl,fun _ => rfl⟩, ?_⟩
    intro m
    obtain ⟨v,hv,e⟩ := List.mem_map.mp m
    exact free (List.mem_map.mpr ⟨v,hv,((classes v hv).away hy).mp e⟩)

/-- Explicit construction suffix. Its existence for the selected union
of subtrees is a separate structural obligation. -/
inductive Suffix (k : Nat) (base : Graph) : Graph → Prop where
  | initial : Suffix k base base
  | step {G : Graph} {u : Nat} {F : List Nat}
      (prev : Suffix k base G) (fresh : u ∉ G.verts) (face : Clique G F)
      (size : F.length = k) : Suffix k base (attach G u F)

variable {base : Graph} {W : List (Fin n)}

theorem Suffix.tree (s : Suffix k base G) (t : KTree k base) : KTree k G := by
  induction s with
  | initial => exact t
  | step _ fresh face size ih => exact KTree.step ih fresh face size

theorem Suffix.subset (s : Suffix k base G) : base.verts ⊆ G.verts := by
  induction s with
  | initial => exact fun _ h => h
  | step _ _ _ _ ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)

/-- Refill in birth order relative to the current, pre-z colouring c.
It does not matter which prior swaps overlap the suffix. -/
theorem refill (s : Suffix k base G) (t : KTree k base) (nw : W.Nodup)
    (old : Proper G c) (start : Proper base c')
    (keep : ∀ v ∈ base.verts, Within W (c v) (c' v)) :
    ∃ d : Coloring n, Proper G d ∧ (∀ v ∈ base.verts, d v = c' v) ∧
      ∀ v ∈ G.verts, Within W (c v) (d v) := by
  induction s with
  | initial => exact ⟨c',start,fun _ _ => rfl,keep⟩
  | @step g u f prev fresh face _ ih =>
    obtain ⟨d,p,fixed,cls⟩ := ih old.restrict
    obtain ⟨z,hz,gap⟩ := face_room nw (face.colors old.restrict) old.missing
      (fun v hv => cls v (face.subset hv))
    have notu (v : Nat) (hv : v ∈ g.verts) : v ≠ u := fun e => fresh (e ▸ hv)
    refine ⟨_,(prev.tree t).extend p fresh face gap,?_,?_⟩
    · intro v hv
      simp [notu v (prev.subset hv),fixed v hv]
    · intro v hv
      rcases List.mem_cons.mp hv with eq | hg
      · subst v; simpa using hz
      · simpa [notu v hg] using cls v hg

/-- Final z repair in §5. v loses one occurrence of the old z colour.
No q-neighbour changes. Other monitored rows have odd colours outside
the group. The constructed suffix colouring keeps all these properties. -/
theorem repair_z (s : Suffix k base G) (t : KTree k base) (nw : W.Nodup)
    (old : Proper G c) (start : Proper base c')
    (keep : ∀ y ∈ base.verts, Within W (c y) (c' y))
    {v z : Nat} (vz : G.Adj v z)
    (vbase : ∀ y, G.Adj v y → y ∈ base.verts)
    (qfixed : ∀ y, G.Adj q y → y ∈ base.verts ∧ c' y = c y)
    (changed : c' z ≠ c z)
    (onlyZ : ∀ y, G.Adj v y → y ≠ z → (c' y = c z ↔ c y = c z))
    (even : multiplicity G c v (c z) % 2 = 0) (qo : OddAt G c q)
    (T : List Nat) (w : Coloring n)
    (safe : ∀ a ∈ T, w a ∉ W ∧ multiplicity G c a (w a) % 2 = 1) :
    ∃ d : Coloring n, Proper G d ∧ (∀ y ∈ base.verts, d y = c' y) ∧
      (∀ y ∈ G.verts, Within W (c y) (d y)) ∧
      multiplicity G c v (c z) = multiplicity G d v (c z) + 1 ∧
      OddAt G d v ∧ OddAt G d q ∧ (∀ a ∈ T, OddAt G d a) := by
  obtain ⟨d,p,fixed,cls⟩ := refill s t nw old start keep
  have sg := (s.tree t).simple
  have lost : multiplicity G c v (c z) = multiplicity G d v (c z) + 1 := by
    apply loses_one sg vz
    · rw [fixed z (vbase z vz)]
      exact changed
    · intro y ey ne
      rw [fixed y (vbase y ey)]
      exact onlyZ y ey ne
  refine ⟨d,p,fixed,cls,lost,⟨c z,by omega⟩,?_,?_⟩
  · obtain ⟨i,hi⟩ := qo
    refine ⟨i,?_⟩
    have eq : multiplicity G d q i = multiplicity G c q i := by
      apply multiplicity_preserved
      intro y ey
      obtain ⟨hy,eq⟩ := qfixed y ey
      rw [fixed y hy,eq]
    rw [eq,hi]
  · intro a ha
    obtain ⟨out,hw⟩ := safe a ha
    refine ⟨w a,?_⟩
    have eq : multiplicity G d a (w a) = multiplicity G c a (w a) :=
      multiplicity_preserved fun y ey => (cls y (sg.ends ey).2.1).away out
    rw [eq,hw]

end KTreeGraph.LocalRepair

namespace KTreeGraph.LocalRepair

variable {n k : Nat} {base G : Graph} {c : Coloring n} {z q v : Nat}
  {t h : Fin n} {W : List (Fin n)}

/-- Move z to t. If t = h there are no t-neighbours in the prefix.
If t = x, every t-neighbour in the prefix must be moved to h. Vertices
deeper in the visible region may keep their old colours if not adjacent
to z, since the suffix is refilled independently. -/
def moveZ (base : Graph) (c : Coloring n) (z : Nat) (t h : Fin n) : Coloring n :=
  fun y => if y = z then t else if base.edge z y && (c y == t) then h else c y

/-- Local hypotheses at the last d-coloured neighbour. In the x case
the old x-clique constraint makes the exposed x-neighbours independent,
and their boundary must avoid h. In the h case the first condition
alone rules out any h-neighbour of z in the prefix. -/
structure Exposed (base : Graph) (c : Coloring n) (z : Nat) (t h : Fin n) : Prop where
  free : ∀ y, base.Adj z y → c y = t → t ≠ h
  clear : ∀ y, base.Adj z y → c y = t → ∀ a, base.Adj y a → a ≠ z → c a ≠ h

theorem Exposed.proper (e : Exposed base c z t h) (sg : Simple base) (p : Proper base c) :
    Proper base (moveZ base c z t h) := by
  have atZ (y : Nat) (ey : base.Adj z y) : moveZ base c z t h y ≠ t := by
    have yz := Ne.symm (sg.ends ey).2.2
    by_cases cy : c y = t
    · have hy := (e.free y ey cy).symm
      change base.edge z y = true at ey
      simpa [moveZ,yz,ey,cy] using hy
    simp [moveZ,yz,cy]
  have away (y a : Nat) (ey : base.Adj z y) (cy : c y = t)
      (ea : base.Adj y a) (az : a ≠ z) : moveZ base c z t h a ≠ h := by
    have ca : c a ≠ t := fun he => p ea (cy.trans he.symm)
    simpa [moveZ,az,ca] using e.clear y ey cy a ea az
  intro y a ea
  by_cases yz : y = z
  · subst y; simpa [moveZ] using (atZ _ ea).symm
  by_cases az : a = z
  · subst a; simpa [moveZ] using atZ _ (sg.symm ea)
  by_cases yhit : base.edge z y = true ∧ c y = t
  · have hy : moveZ base c z t h y = h := by simp [moveZ,yz,yhit.1,yhit.2]
    rw [hy]
    exact (away y a yhit.1 yhit.2 ea az).symm
  by_cases ahit : base.edge z a = true ∧ c a = t
  · have ha : moveZ base c z t h a = h := by simp [moveZ,az,ahit.1,ahit.2]
    rw [ha]
    exact away a y ahit.1 ahit.2 (sg.symm ea) yz
  simpa only [moveZ, if_neg yz, if_neg az, Bool.and_eq_true, beq_iff_eq,
    if_neg yhit, if_neg ahit] using p ea

theorem moveZ_within (dz : c z ∈ W) (tw : t ∈ W) (hw : h ∈ W) (y : Nat) :
    Within W (c y) (moveZ base c z t h y) := by
  by_cases yz : y = z
  · subst y
    simp [Within,moveZ,dz,tw]
  by_cases hit : base.edge z y = true ∧ c y = t
  · simp [Within,moveZ,yz,hit.1,hit.2,hw,tw]
  simp only [moveZ,if_neg yz,Bool.and_eq_true,beq_iff_eq,if_neg hit]
  exact ⟨Iff.rfl,fun _ => rfl⟩

theorem Suffix.restrict (s : Suffix k base G) (p : Proper G c) : Proper base c := by
  induction s with
  | initial => exact p
  | step _ _ _ _ ih => exact ih p.restrict

/-- The complete local operation, conditional on a suitable prefix/suffix,
the exposed neighbourhood at z and the old witness data. Take W = [d,h,x]
and t = h or x. The conclusion supplies a proper colouring and preserves
all protected rows, without assuming a legal intermediate recolouring. -/
theorem repair_exposed (s : Suffix k base G) (tree : KTree k base) (nw : W.Nodup)
    (old : Proper G c) (dz : c z ∈ W) (tw : t ∈ W) (hw : h ∈ W)
    (dt : c z ≠ t) (dh : c z ≠ h) (e : Exposed base c z t h)
    (vz : G.Adj v z) (vbase : ∀ y, G.Adj v y → y ∈ base.verts)
    (outside : ∀ y, G.Adj q y → y ∈ base.verts ∧ y ≠ z ∧
      (base.Adj z y → c y ≠ t))
    (even : multiplicity G c v (c z) % 2 = 0) (qo : OddAt G c q)
    (T : List Nat) (w : Coloring n)
    (safe : ∀ a ∈ T, w a ∉ W ∧ multiplicity G c a (w a) % 2 = 1) :
    ∃ d : Coloring n, Proper G d ∧ (∀ y ∈ base.verts, d y = moveZ base c z t h y) ∧
      (∀ y ∈ G.verts, Within W (c y) (d y)) ∧
      multiplicity G c v (c z) = multiplicity G d v (c z) + 1 ∧
      OddAt G d v ∧ OddAt G d q ∧ (∀ a ∈ T, OddAt G d a) := by
  apply repair_z s tree nw old (e.proper tree.simple (s.restrict old))
    (fun y _ => moveZ_within dz tw hw y) vz vbase _ _ _ even qo T w safe
  · intro y ey
    obtain ⟨hy,ne,far⟩ := outside y ey
    have miss : ¬(base.edge z y = true ∧ c y = t) := fun g => far g.1 g.2
    exact ⟨hy,by simp only [moveZ,if_neg ne,Bool.and_eq_true,beq_iff_eq,if_neg miss]⟩
  · simpa [moveZ] using Ne.symm dt
  · intro y _ yz
    by_cases cy : c y = t
    · cases ey : base.edge z y
      · simp [moveZ,yz,cy,ey,Ne.symm dt]
      · simp [moveZ,yz,cy,ey,Ne.symm dt,Ne.symm dh]
    simp [moveZ,yz,cy]

end KTreeGraph.LocalRepair
