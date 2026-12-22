import FullBag

/-!
Section 6 on actual zones. Colours index the seats of the abstract bag.
We use the two repair lemmas of Blockers.Bag.section_six directly with
graph regions, so no list of colours below a fictitious first bag is
needed for a child whose endpoint is a face.
-/
namespace KTreeGraph.GoodBag

open Blockers Separator Composition FullBag

variable {G : Graph} {n : Nat} {I : Type} {B : I → Zone G}
  {rank : I → Nat} {i : I} {c : Coloring n}

/-- One child per occupied outgoing face. The list may be empty. -/
structure Layout (B : I → Zone G) (rank : I → Nat) (i : I) where
  T : List Nat
  q : Nat
  L : List I
  drop : I → Nat
  geo : Geometry (B i) T q
  nd : L.Nodup
  common : ∀ j ∈ L, (B j).boundary = q :: T
  separate : ∀ j ∈ L, ∀ l ∈ L, j ≠ l →
    ∀ u, (B j).inside u = true → (B l).inside u = false
  inside : ∀ j ∈ L, ∀ u, (B j).inside u = true → strict (B i) q u = true
  cover : ∀ u, strict (B i) q u = true → covers B L u
  smaller : ∀ j ∈ L, rank j < rank i
  seat : ∀ j ∈ L, drop j ∈ T
  unique : ∀ j ∈ L, ∀ l ∈ L, drop j = drop l → j = l
  unseen : ∀ j ∈ L, ∀ u, (B j).inside u = true → ¬ G.Adj (drop j) u
  shape : ∀ j ∈ L, ∀ b, (B j).full = some b →
    Geometry (B j) b.face b.tip ∧
    ∀ v, v ∈ b.face ↔ v ∈ q :: T ∧ v ≠ drop j

structure Scene (B : I → Zone G) (rank : I → Nat) (i : I) (c : Coloring n)
    extends Layout B rank i where
  h : Fin n
  sg : Simple G
  proper : Proper G c
  good : goodOn G c (B i).boundary
  tipGood : OddAt G c q
  absent : ∀ v ∈ T, c v ≠ h
  free : ∀ u, (B i).inside u = true → c u ≠ h
  size : 3 ≤ T.length
  palette : n = T.length + 2

namespace Scene
variable (s : Scene B rank i c)

abbrev M := s.q :: s.T
abbrev D := strict (B i) s.q
abbrev label (j : I) := (c (s.drop j)).val

theorem outsideM (v : Nat) (hv : v ∈ s.M) : s.D v = false := by
  rcases List.mem_cons.mp hv with rfl | ht
  · simp [D,strict]
  simp [D,strict,(B i).disjoint v (s.geo.boundary ht)]

theorem nq (v : Nat) (hv : v ∈ s.T) : v ≠ s.q := by
  intro e
  have out := (B i).disjoint _ (s.geo.boundary hv)
  rw [e,s.geo.tip] at out
  contradiction

theorem clique : Clique G s.M := by
  have qv : s.q ∈ G.verts := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide) s.size)
    exact (s.sg.ends (s.geo.joined v hv)).1
  refine ⟨List.nodup_cons.mpr ⟨fun m => s.nq _ m rfl,s.geo.face.nodup⟩,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · exact qv
    exact s.geo.face.subset ht
  intro v w hv hw ne
  rcases List.mem_cons.mp hv with rfl | hv <;> rcases List.mem_cons.mp hw with rfl | hw
  · contradiction
  · exact s.geo.joined _ hw
  · exact s.sg.symm (s.geo.joined _ hv)
  exact s.geo.face.pair hv hw ne

theorem inj {v w : Nat} (hv : v ∈ s.M) (hw : w ∈ s.M)
    (e : (c v).val = (c w).val) : v = w :=
  Classical.byContradiction fun ne => s.proper (s.clique.pair hv hw ne) (Fin.ext e)

theorem missing (v : Nat) (hv : v ∈ s.M) : c v ≠ s.h := by
  rcases List.mem_cons.mp hv with rfl | ht
  · exact s.free _ s.geo.tip
  exact s.absent v ht

theorem front (v : Nat) (hv : v ∈ s.M) : OddAt G c v := by
  rcases List.mem_cons.mp hv with rfl | ht
  · exact s.tipGood
  exact s.good _ (s.geo.boundary ht)

abbrev colors := s.M.map fun v => (c v).val

noncomputable def vertex (x : Nat) : Nat :=
  if e : ∃ v ∈ s.M, (c v).val = x then e.choose else s.q

theorem recover {x : Nat} (hx : x ∈ s.colors) :
    s.vertex x ∈ s.M ∧ (c (s.vertex x)).val = x := by
  have e : ∃ v ∈ s.M, (c v).val = x := List.mem_map.mp hx
  rw [vertex,dif_pos e]
  exact e.choose_spec

theorem mem {v : Nat} (hv : v ∈ s.M) : (c v).val ∈ s.colors :=
  List.mem_map.mpr ⟨v,hv,rfl⟩

theorem left {v : Nat} (hv : v ∈ s.M) : s.vertex (c v).val = v :=
  s.inj (s.recover (s.mem hv)).1 hv (s.recover (s.mem hv)).2

theorem color_of_inside {v : Nat} (hv : (B i).inside v = true) :
    (c v).val ∈ s.colors := by
  have af : s.h ∉ s.M.map c := by
    intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact s.missing x hx e
  by_cases m : c v ∈ s.M.map c
  · obtain ⟨x,hx,e⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨x,hx,congrArg Fin.val e⟩
  have nd := List.nodup_cons.mpr ⟨show c v ∉ s.h :: s.M.map c by
    simpa only [List.mem_cons,not_or] using And.intro (s.free v hv) m,List.nodup_cons.mpr ⟨af,s.clique.colors s.proper⟩⟩
  have le := nd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simp only [M,List.length_finRange,List.length_cons,List.length_map] at le
  have := s.palette
  omega

noncomputable def bag : Bag where
  M := s.colors
  q := (c s.q).val
  h := s.h.val
  H := fun x => row G c (s.vertex x)
  D := fun x => region G c s.D (s.vertex x)
  nd := by
    apply List.pairwise_map.mpr
    exact s.clique.nodup.imp_of_mem fun hv hw ne e => ne (s.inj hv hw e)
  inside := s.mem (.head _)
  outside := by
    intro m
    exact s.missing _ (s.recover m).1 (Fin.ext (s.recover m).2)
  nz := fun _ m => odd_iff.mp (s.front _ (s.recover m).1)
  proper := by
    intro x hx
    exact (congrArg (row G c (s.vertex x)) (s.recover hx).2.symm).trans
      (own_false s.proper _)
  diagonal := by
    intro x hx
    exact (congrArg (region G c s.D (s.vertex x)) (s.recover hx).2.symm).trans
      (region_own_false s.proper _ _)
  clean := by
    rw [s.left (.head _)]
    apply parity_of_false
    intro u _ e
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at e
    cases hu : (B i).inside u with
    | true => exact s.free u hu e.2
    | false => exact s.absent u (s.geo.attach s.geo.tip hu e.1) e.2

theorem label_mem {j : I} (hj : j ∈ s.L) : s.label j ∈ s.bag.M :=
  s.mem (.tail _ (s.seat _ hj))

theorem label_inj {j l : I} (hj : j ∈ s.L) (hl : l ∈ s.L)
    (e : s.label j = s.label l) : j = l :=
  s.unique _ hj _ hl (s.inj (.tail _ (s.seat _ hj)) (.tail _ (s.seat _ hl)) e)

theorem label_ne {j : I} (hj : j ∈ s.L) : s.label j ≠ s.bag.q :=
  fun e => s.nq _ (s.seat j hj) (s.inj (.tail _ (s.seat _ hj)) (.head _) e)

theorem vq : s.vertex s.bag.q = s.q := s.left (.head _)

theorem big : 4 ≤ s.bag.M.length := by
  change 4 ≤ s.colors.length
  simp only [colors,M,List.length_map,List.length_cons]
  exact Nat.succ_le_succ s.size


theorem finish {d : Coloring n} (pr : Proper G d) (fixed : ∀ u, s.D u = false → d u = c u)
    (frontD : goodOn G d s.M) (key : Nat)
    (tests : ∀ j ∈ s.L, ∃ x ∈ s.bag.M,
      (∀ u, (B j).inside u = true → (d u).val ≠ x) ∧
      (x = s.label j → x = key ∧ ¬ exceptional (B j) d (c (s.vertex x)))) :
    Nonempty (Step B rank i c) := by
  classical
  have usable (j : I) (hj : j ∈ s.L) :
      permissible (B j) d ∧ (s.label j ≠ key → stable (B j) d) := by
    obtain ⟨x,hx,miss,test⟩ := tests j hj
    obtain ⟨m,e⟩ := s.recover hx
    have avoids (u : Nat) (hu : (B j).inside u = true) : d u ≠ c (s.vertex x) :=
      fun eq => miss u hu ((congrArg Fin.val eq).trans e)
    by_cases eq : x = s.label j
    · exact ⟨⟨_,avoids,(test eq).2⟩,fun ne => (ne (eq.symm.trans (test eq).1)).elim⟩
    have st : stable (B j) d := by
      refine ⟨_,avoids,?_⟩
      intro b hb
      have ne : s.vertex x ≠ s.drop j := by
        intro h
        apply eq
        rw [← e, h]
      exact ⟨_,((s.shape _ hj b hb).2 _).mpr ⟨m,ne⟩,by rw [s.common j hj]; exact m,
        fixed _ (s.outsideM _ m)⟩
    exact ⟨st.now,fun _ => st⟩
  have order : ∃ L : List I, L.Nodup ∧ (∀ j, j ∈ L ↔ j ∈ s.L) ∧ Ordered B d L := by
    by_cases ex : ∃ j ∈ s.L, s.label j = key
    · obtain ⟨j,hj,ek⟩ := ex
      refine ⟨j :: s.L.erase j,List.nodup_cons.mpr ⟨fun m =>
        (s.nd.mem_erase_iff.mp m).1 rfl,s.nd.erase _⟩,?_,(usable _ hj).1,?_⟩
      · intro l
        rw [List.mem_cons,s.nd.mem_erase_iff]
        by_cases e : l = j
        · simp [e,hj]
        simp [e]
      intro l hl
      obtain ⟨ne,meml⟩ := s.nd.mem_erase_iff.mp hl
      exact (usable _ meml).2 fun eq => ne (s.label_inj meml hj (eq.trans ek.symm))
    refine ⟨s.L,s.nd,fun _ => Iff.rfl,?_⟩
    generalize e : s.L = L
    cases L with
    | nil => trivial
    | cons j L =>
      refine ⟨(usable j (e.symm ▸ List.mem_cons_self ..)).1,?_⟩
      intro l hl
      have m : l ∈ s.L := by rw [e]; exact .tail _ hl
      exact (usable l m).2 fun eq => ex ⟨_,m,eq⟩
  obtain ⟨L,nd,memL,ord⟩ := order
  have parent (u : Nat) (hu : (B i).inside u = false) : d u = c u :=
    fixed u (by simp [D,strict,hu])
  refine ⟨⟨d,s.M,L,pr,parent,fun j hj => s.common j ((memL j).mp hj),
    nd.imp_of_mem (fun hj hl ne => s.separate _ ((memL _).mp hj) _ ((memL _).mp hl) ne),
    ?_,fun j hj => s.smaller _ ((memL j).mp hj),frontD,?_,ord⟩⟩
  · intro j hj u hu
    exact (Bool.and_eq_true _ _ |>.mp (s.inside j ((memL j).mp hj) u hu)).1
  intro u hu uncov
  rcases hu with bd | inn
  · by_cases ht : u ∈ s.T
    · exact frontD u (.tail _ ht)
    exact transport (R := fun y => (B i).inside y = true) s.sg
      (fun _ _ hin out edge => s.geo.attach hin (Bool.eq_false_iff.mpr out) edge)
      (fun y out => parent y (Bool.eq_false_iff.mpr out))
      (Bool.eq_false_iff.mp ((B i).disjoint u bd)) ht (s.good u bd)
  by_cases e : u = s.q
  · rw [e]; exact frontD _ (.head _)
  obtain ⟨j,hj,m⟩ := s.cover u (by simp [strict,inn,e])
  exact (uncov ⟨_,(memL j).mpr hj,m⟩).elim

def uniform (a : Nat) := replace c s.D a s.h

theorem good_trial {a : Nat} (ga : s.bag.Good a) :
    Proper G (s.uniform a) ∧ goodOn G (s.uniform a) s.M := by
  refine ⟨proper_replace s.sg s.proper (s.geo.clear s.absent s.free) _,?_⟩
  intro v hv
  have rowGood := ga.2 _ (s.mem hv)
  change change (row G c (s.vertex (c v).val)) s.h.val a
    (region G c s.D (s.vertex (c v).val) a) ≠ zero at rowGood
  rw [s.left hv,← replacement_row] at rowGood
  exact odd_iff.mpr rowGood

theorem easy {a : Nat} (ga : s.bag.Good a)
    (ok : ∀ j ∈ s.L, a = s.label j → ¬ exceptional (B j) (s.uniform a) (c (s.vertex a))) :
    Nonempty (Step B rank i c) := by
  obtain ⟨p,g⟩ := s.good_trial ga
  refine s.finish p (fun _ out => outside out) g a ?_
  intro j hj
  exact ⟨a,ga.1,fun u hu => omitted (s.inside _ hj u hu) (s.bag.ne_h ga.1).symm,
    fun e => ⟨rfl,ok j hj e⟩⟩


noncomputable def counts (j : I) : Table := fun v =>
  region G c (B j).inside (s.vertex v)

theorem no_count {j : I} (hj : j ∈ s.L) (x : Nat) :
    s.counts j (s.label j) x = false := by
  unfold counts label
  rw [s.left (.tail _ (s.seat j hj))]
  apply parity_of_false
  intro u _ hit
  simp only [Bool.and_eq_true] at hit
  exact s.unseen j hj _ hit.1.1 hit.1.2

theorem obstruction {a : Nat} {j : I} (hj : j ∈ s.L) (ea : a = s.label j)
    (bad : exceptional (B j) (s.uniform a) (c (s.vertex a))) :
    ∃ A, s.bag.Obstructed a A ∧ s.bag.SameCounts a A (s.counts j) ∧
      s.counts j s.bag.q a = true := by
  obtain ⟨b,hb,_,_,_,failed,univ⟩ := bad
  obtain ⟨geom,face⟩ := s.shape j hj b hb
  have aq : a ≠ s.bag.q := ea ▸ s.label_ne hj
  have am : a ∈ s.bag.M := ea ▸ s.label_mem hj
  have av := (s.recover am).2
  have qf : s.q ∈ b.face := (face _).mpr ⟨.head _, (s.nq _ (s.seat _ hj)).symm⟩
  have under := s.inside j hj _ geom.tip
  have inner : (B i).inside b.tip = true := (Bool.and_eq_true _ _ |>.mp under).1
  have init : (c b.tip).val = a := by
    have m := s.color_of_inside inner
    obtain ⟨mv,eq⟩ := s.recover m
    by_cases e : s.vertex (c b.tip).val = s.drop j
    · exact eq.symm.trans ((congrArg (fun v => (c v).val) e).trans ea.symm)
    exact (s.proper (geom.joined _ ((face _).mpr ⟨mv,e⟩)) (Fin.ext eq.symm)).elim
  let A : Table := fun v => region G (s.uniform a) (strict (B j) b.tip) (s.vertex v)
  have fit (x : Nat) (hx : x ∈ s.bag.M.erase a) : s.vertex x ∈ b.face := by
    obtain ⟨ne,m⟩ := s.bag.nd.mem_erase_iff.mp hx
    refine (face _).mpr ⟨(s.recover m).1,fun eq => ne ?_⟩
    exact (s.recover m).2.symm.trans ((congrArg (fun v => (c v).val) eq).trans ea.symm)
  refine ⟨A,⟨aq,?_⟩,?_,?_⟩
  · intro x hx
    have xf := fit x hx
    obtain ⟨v,hv,fail⟩ := failed _ xf
    obtain ⟨vm,ne⟩ := (face _).mp hv
    have va : (c v).val ≠ a := fun e =>
      ne (s.inj vm (.tail _ (s.seat _ hj)) (e.trans ea))
    have vx : (s.uniform a (s.vertex x)).val = x := by
      unfold uniform
      rw [outside (s.outsideM _ ((face _).mp xf).1)]
      exact (s.recover (s.bag.nd.mem_erase_iff.mp hx).2).2
    refine ⟨(c v).val,s.bag.nd.mem_erase_iff.mpr ⟨va,s.mem vm⟩,?_⟩
    rw [vx] at fail
    change change (change (row G c (s.vertex (c v).val)) s.h.val a
      (region G c s.D (s.vertex (c v).val) a)) a x
      (region G (s.uniform a) (strict (B j) b.tip) (s.vertex (c v).val) x) = zero
    rw [s.left vm,← replacement_row]
    have e := Classical.byContradiction
      (p := row G (replace (s.uniform a) (strict (B j) b.tip) x (c (s.vertex a))) v = zero)
      fun nz => fail (odd_iff.mpr nz)
    rw [replacement_row,av] at e
    exact e
  · intro v _ x xa xh
    change x ≠ s.h.val at xh
    unfold counts A region
    congr 1
    funext u
    by_cases ut : u = b.tip
    · subst u
      simp [strict,init,xa.symm]
    have iff : (s.uniform a u).val = x ↔ (c u).val = x := by
      unfold uniform replace
      split
      · rename_i m
        simp [xh.symm,m.2,xa.symm]
      exact Iff.rfl
    have ne : (u != b.tip) = true := by simpa using ut
    simp [strict,ne,iff]
  change region G c (B j).inside (s.vertex s.bag.q) a = true
  rw [s.vq]
  have ed := s.sg.symm (geom.joined _ qf)
  have pred : (fun u => (B j).inside u && G.edge s.q u && decide ((c u).val = a)) =
      (fun u => u == b.tip) := by
    funext u
    by_cases e : u = b.tip
    · change G.edge s.q b.tip = true at ed
      simp [e,geom.tip,ed,init]
    have ne (hu : (B j).inside u = true) : (c u).val ≠ a :=
      fun eq => s.proper (univ u hu e) (Fin.ext (eq.trans init.symm))
    cases hu : (B j).inside u with
    | true => simp [e,ne hu]
    | false => simp [e]
  unfold region parity
  rw [pred,← List.count_eq_countP,s.sg.nodup.count,if_pos (s.sg.ends ed).2.1]
  rfl


def mask (B : I → Zone G) (J : List I) (u : Nat) : Bool :=
  J.any fun j => (B j).inside u

theorem mask_sub {J : List I} (sub : J ⊆ s.L) {u : Nat} (m : mask B J u = true) :
    s.D u = true := by
  obtain ⟨j,hj,hu⟩ := List.any_eq_true.mp m
  exact s.inside _ (sub hj) u hu

theorem mask_at {J : List I} (sub : J ⊆ s.L) {j : I} (hj : j ∈ s.L)
    {u : Nat} (hu : (B j).inside u = true) :
    mask B J u = true ↔ j ∈ J := by
  constructor
  · intro m
    obtain ⟨l,hl,hm⟩ := List.any_eq_true.mp m
    by_cases e : j = l
    · exact e.symm ▸ hl
    rw [s.separate _ hj _ (sub hl) e u hu] at hm
    contradiction
  exact fun h => List.any_eq_true.mpr ⟨j,h,hu⟩

theorem mask_cons {j : I} {J : List I} (sub : j :: J ⊆ s.L) (ne : j ∉ J)
    (v x : Nat) : region G c (mask B (j :: J)) v x =
    (region G c (B j).inside v x ^^ region G c (mask B J) v x) := by
  unfold region
  rw [← parity_xor]
  congr 1
  funext u
  have eq : mask B (j :: J) u = ((B j).inside u || mask B J u) := by
    simp [mask]
  rw [eq]
  cases m : (B j).inside u with
  | true =>
    have no : mask B J u = false := Bool.eq_false_iff.mpr fun e =>
      ne ((s.mask_at (fun _ h => sub (.tail j h)) (sub (.head _)) m).mp e)
    simp [no]
  | false => simp

theorem full_mask : mask B s.L = s.D := by
  funext u
  exact Bool.eq_iff_iff.mpr ⟨fun m => s.mask_sub (fun _ h => h) m,
    fun m => List.any_eq_true.mpr (s.cover _ m)⟩

theorem one_mask (j : I) : mask B [j] = (B j).inside := by
  funext u
  simp [mask]

theorem other {j : I} (hj : j ∈ s.L) {a : Nat}
    (odd : s.counts j s.bag.q a = true) (even : s.bag.D s.bag.q a = false) :
    ∃ l ∈ s.L, l ≠ j ∧ s.counts l s.bag.q a = true := by
  classical
  apply Classical.byContradiction
  intro no
  let v := s.vertex s.bag.q
  have all (J : List I) (nd : J.Nodup) (sub : J ⊆ s.L) :
      region G c (mask B J) v a = decide (j ∈ J) := by
    induction J with
    | nil =>
      apply parity_of_false
      simp [mask]
    | cons l L ih =>
      obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
      have ml := sub (.head _)
      rw [s.mask_cons sub ne, ih nd' (fun _ h => sub (.tail _ h))]
      by_cases e : l = j
      · subst l
        change (s.counts j s.bag.q a ^^ decide (j ∈ L)) = _
        simp [odd,ne]
      have off : region G c (B l).inside v a = false :=
        Bool.eq_false_iff.mpr fun h => no ⟨l,ml,e,h⟩
      simp [off,Ne.symm e]
  have bad := all s.L s.nd (fun _ h => h)
  rw [s.full_mask,decide_eq_true hj] at bad
  exact Bool.noConfusion (bad.symm.trans even)

def rest (J : List I) (u : Nat) : Bool := s.D u && !(mask B J u)

def patch (J : List I) (a x : Nat) :=
  replace (replace c (s.rest J) a s.h) (mask B J) x s.h

theorem patch_proper {J : List I} (sub : J ⊆ s.L) (a x : Nat) :
    Proper G (s.patch J a x) := by
  have clear := s.geo.clear s.absent s.free
  have rem : Clear G c (s.rest J) s.h :=
    fun _ _ hu e => clear (Bool.and_eq_true _ _ |>.mp hu).1 e
  refine proper_replace s.sg (proper_replace s.sg s.proper rem _) ?_ _
  intro u v m e
  have fresh := clear (s.mask_sub sub m) e
  have out : s.rest J v = false := by
    apply Bool.eq_false_iff.mpr
    intro r
    simp only [rest,Bool.and_eq_true,Bool.not_eq_true'] at r
    obtain ⟨j,hj,hu⟩ := List.any_eq_true.mp m
    have no : (B j).inside v = false := Bool.eq_false_iff.mpr fun h =>
      Bool.noConfusion ((List.any_eq_true.mpr ⟨j,hj,h⟩ : mask B J v = true).symm.trans r.2)
    have bd := (B j).separate hu no e
    rw [s.common j (sub hj)] at bd
    exact Bool.noConfusion (r.1.symm.trans (s.outsideM _ bd))
  rw [outside out]
  exact fresh

theorem patch_fixed {J : List I} (sub : J ⊆ s.L) (a x u : Nat) (out : s.D u = false) :
    s.patch J a x u = c u := by
  have mo : mask B J u = false := Bool.eq_false_iff.mpr fun m =>
    Bool.noConfusion ((s.mask_sub sub m).symm.trans out)
  have ro : s.rest J u = false := by simp [rest,out]
  exact (outside mo).trans (outside ro)

theorem patch_row (J : List I) (a x v : Nat) :
    row G (s.patch J a x) v =
    change (change (row G c v) s.h.val a (region G c (s.rest J) v a))
      s.h.val x (region G c (mask B J) v x) := by
  have eq : region G (replace c (s.rest J) a s.h) (mask B J) v x =
      region G c (mask B J) v x := by
    unfold region
    congr 1
    funext u
    cases m : mask B J u with
    | false => simp
    | true =>
      have r : s.rest J u = false := by simp [rest,m]
      rw [outside r]
  unfold patch
  rw [replacement_row,replacement_row,eq]

theorem rest_count {J : List I} (sub : J ⊆ s.L) (v a : Nat) :
    region G c (s.rest J) v a = (region G c s.D v a ^^ region G c (mask B J) v a) := by
  unfold region
  rw [← parity_xor]
  congr 1
  funext u
  unfold rest
  cases m : mask B J u with
  | true => simp [s.mask_sub sub m]
  | false => simp


/-- The sole possible early call omits a. In the two-choice case
it belongs to J, so the last hypothesis is vacuous. -/
theorem patch_step {J : List I} {a x : Nat} (sub : J ⊆ s.L)
    (am : a ∈ s.bag.M) (xm : x ∈ s.bag.M)
    (keep : ∀ j ∈ J, x ≠ s.label j)
    (nz : ∀ v ∈ s.bag.M, row G (s.patch J a x) (s.vertex v) ≠ zero)
    (ruled : ∀ j ∈ s.L, j ∉ J → a = s.label j →
      ∀ t, t ≠ a → row G (s.patch J a x) s.q ≠ pair a t) :
    Nonempty (Step B rank i c) := by
  have pd := s.patch_proper sub a x
  have gd : goodOn G (s.patch J a x) s.M := by
    intro v hv
    have m := nz _ (s.mem hv)
    rw [s.left hv] at m
    exact odd_iff.mpr m
  refine s.finish pd (s.patch_fixed sub a x) gd a ?_
  intro j hj
  by_cases m : j ∈ J
  · refine ⟨x,xm,?_,fun e => (keep j m e).elim⟩
    intro u hu
    exact omitted ((s.mask_at sub hj hu).mpr m) (s.bag.ne_h xm).symm
  refine ⟨a,am,?_,?_⟩
  · intro u hu
    have out : mask B J u = false := Bool.eq_false_iff.mpr fun e =>
      m ((s.mask_at sub hj hu).mp e)
    have r : s.rest J u = true := by
      have hit : s.D u = true := s.inside j hj u hu
      simp [rest,hit,out]
    unfold patch
    rw [outside out]
    exact omitted r (s.bag.ne_h am).symm
  intro e
  refine ⟨rfl,?_⟩
  rintro ⟨b,hb,_,miss,_,fail,_⟩
  obtain ⟨geom,face⟩ := s.shape j hj b hb
  have qf : s.q ∈ b.face := (face _).mpr ⟨.head _, (s.nq _ (s.seat _ hj)).symm⟩
  obtain ⟨π,_,perm,rows⟩ :=
    blocked_clique geom.face pd miss (fun v hv => gd v ((face _).mp hv).1) fail
  have eq := (rows _ qf).2.1
  rw [(s.recover am).2] at eq
  apply ruled j hj m e _ _ eq
  obtain ⟨u,hu,col⟩ := List.mem_map.mp (perm.image _ qf)
  intro ne
  exact miss u hu (Fin.ext ((col.trans ne).trans (s.recover am).2.symm))

theorem two {a b : Nat} {A C : Table} {π f ρ g : Nat → Nat} {j l : I}
    (hj : j ∈ s.L) (hl : l ∈ s.L) (ea : a = s.label j) (eb : b = s.label l)
    (ab : a ≠ b) (p : s.bag.Pattern a A π f) (t : s.bag.Pattern b C ρ g)
    (ca : s.bag.SameCounts a A (s.counts j))
    (cb : s.bag.SameCounts b C (s.counts l)) :
    Nonempty (Step B rank i c) := by
  have jl : j ≠ l := by intro e; subst l; exact ab (ea.trans eb.symm)
  have sub : [j,l] ⊆ s.L := by
    intro u m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> assumption
  let R : Table := fun v => region G c (s.rest [j,l]) (s.vertex v)
  obtain ⟨v,hv,va,_,_,_,za,zb,_,_,safe⟩ :=
    Bag.double_repair p t ab s.big ca cb R
  have zm := (p.image_data (s.bag.nd.mem_erase_iff.mpr ⟨va,hv⟩)).2
  refine s.patch_step sub p.good.1 zm ?_ ?_ ?_
  · intro u m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact fun e => za (e.trans ea.symm)
    exact fun e => zb (e.trans eb.symm)
  · intro w hw
    rw [s.patch_row,s.mask_cons sub (by simp [jl]),one_mask]
    exact safe w hw
  intro u mu out e
  have eq := s.label_inj mu hj (e.symm.trans ea)
  exact (out (by simp [eq])).elim

theorem one {a : Nat} {A : Table} {π f : Nat → Nat} {j : I}
    (hj : j ∈ s.L) (ea : a = s.label j) (p : s.bag.Pattern a A π f)
    (odd : s.counts j s.bag.q a = true) (only : ∀ x, s.bag.Good x → x = a) :
    Nonempty (Step B rank i c) := by
  obtain ⟨l,hl,ne,oddL⟩ := s.other hj odd p.qpar
  have ba : s.label l ≠ a := fun e => ne (s.label_inj hl hj (e.trans ea))
  have bm : s.label l ∈ s.bag.M.erase a := s.bag.nd.mem_erase_iff.mpr ⟨ba,s.label_mem hl⟩
  obtain ⟨_,xb,_,safe,_,ruled⟩ :=
    Bag.single_repair p only bm (s.label_ne hl) (s.no_count hl) oddL
  have sub : [l] ⊆ s.L := by simpa using hl
  let x := π (s.label l)
  have actual (v : Nat) : row G (s.patch [l] a x) (s.vertex v) =
      s.bag.singleChange a x (s.counts l) v := by
    rw [s.patch_row,s.rest_count sub,one_mask]
    rfl
  refine s.patch_step sub p.good.1 (p.image_data bm).2 ?_ ?_ ?_
  · intro u m
    have eq := List.mem_singleton.mp m
    subst u
    exact xb
  · intro w hw
    rw [actual]
    exact safe _ hw
  intro _ _ _ _ t ta
  have eq := actual s.bag.q
  rw [s.vq] at eq
  rw [eq]
  exact ruled t ta

/-- Section 6 with both the trial and the exceptional repairs.
No hypothesis about the parities contributed by individual children,
or about the existence of a successful replacement, is required. -/
theorem step (s : Scene B rank i c) : Nonempty (Step B rank i c) := by
  classical
  by_cases out : ∃ a, s.bag.Good a ∧ ∀ j ∈ s.L, a = s.label j →
      ¬ exceptional (B j) (s.uniform a) (c (s.vertex a))
  · obtain ⟨a,ga,ok⟩ := out
    exact s.easy ga ok
  have data (a : Nat) (ga : s.bag.Good a) :
      ∃ j ∈ s.L, a = s.label j ∧ ∃ A π f,
        s.bag.Pattern a A π f ∧ s.bag.SameCounts a A (s.counts j) ∧
        s.counts j s.bag.q a = true := by
    have hit : ∃ j ∈ s.L, a = s.label j ∧
        exceptional (B j) (s.uniform a) (c (s.vertex a)) :=
      Classical.byContradiction fun no =>
        out ⟨a,ga,fun j hj e bad => no ⟨j,hj,e,bad⟩⟩
    obtain ⟨j,hj,ea,bad⟩ := hit
    obtain ⟨A,ob,ca,odd⟩ := s.obstruction hj ea bad
    obtain ⟨π,f,p⟩ := s.bag.pattern_of_obstructed ga ob
    exact ⟨j,hj,ea,A,π,f,p,ca,odd⟩
  obtain ⟨a,ga⟩ := s.bag.good_exists
  obtain ⟨j,hj,ea,A,π,f,p,ca,odd⟩ := data a ga
  by_cases more : ∃ b, s.bag.Good b ∧ b ≠ a
  · obtain ⟨b,gb,ba⟩ := more
    obtain ⟨l,hl,eb,C,ρ,g,t,cb,_⟩ := data b gb
    exact s.two hj hl ea eb ba.symm p t ca cb
  exact s.one hj ea p odd fun b gb => Classical.byContradiction fun ne => more ⟨b,gb,ne⟩

end Scene
end KTreeGraph.GoodBag

