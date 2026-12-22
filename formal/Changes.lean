import Fork
import Auxiliary

/-!
The two sufficient changes in Section 7. In an actual exceptional
branch we identify each old seat by its colour, apply the algebraic
change lemma, then discharge the branch with the universal tip.
-/
namespace KTreeGraph.GoodBag.Layout

open Blockers Composition FullBag Separator Auxiliary

variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i j l t : I} {n u : Nat} {c d : Coloring n} {h : Fin n} {b : Full}
    {s : GoodBag.Layout Z rank i}

/-- The original input plus the particular exceptional child. -/
structure Obstacle (s : GoodBag.Layout Z rank i) (c : Coloring n)
    (h : Fin n) (j : I) (b : Full) : Prop where
  sg : Simple G
  pr : Proper G c
  good : goodOn G c (Z i).boundary
  free : ∀ y, (Z i).inside y = true → c y ≠ h
  has : j ∈ s.L
  omitted : c (s.drop j) = h
  full : (Z j).full = some b
  bad : exceptional (Z j) c h

namespace Obstacle
variable (o : s.Obstacle c h j b)
include o

theorem geom : Geometry (Z j) b.face b.tip := (s.shape _ o.has _ o.full).1

theorem face (v : Nat) : v ∈ b.face ↔ v ∈ s.q :: s.T ∧ v ≠ s.drop j :=
  (s.shape _ o.has _ o.full).2 v

theorem all_free {l : I} (ml : l ∈ s.L) (v : Nat) (hv : (Z l).inside v = true) :
    c v ≠ h := o.free _ ((Bool.and_eq_true ..).mp (s.inside _ ml _ hv)).1

theorem properties :
    (∀ v ∈ b.face, c v ≠ h) ∧ row G c b.tip = zero ∧
    (∀ x ∈ b.face, ∃ v ∈ b.face, ¬OddAt G
      (replace c (strict (Z j) b.tip) (c x).val h) v) ∧
    (∀ v, (Z j).inside v = true → v ≠ b.tip → G.Adj v b.tip) := by
  obtain ⟨a,ha,_,absent,blank,fail,all⟩ := o.bad
  have eq := Option.some.inj (ha.symm.trans o.full)
  subst a
  exact ⟨absent,Classical.byContradiction fun e => blank (odd_iff.mpr e),fail,all⟩

theorem front : goodOn G c (s.q :: s.T) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | m
  · apply o.sg.oddAt_of_unique (s.geo.joined _ (s.seat j o.has))
    intro y e eq
    have out : (Z i).inside y = false := Bool.eq_false_iff.mpr fun yes =>
      o.free _ yes (eq.trans o.omitted)
    have m := s.geo.attach s.geo.tip out e
    exact Classical.byContradiction fun ne =>
      o.pr (s.geo.face.pair m (s.seat _ o.has) ne) eq
  exact o.good _ (s.geo.boundary m)

theorem bag_ne (v : Nat) (m : v ∈ s.q :: s.T) : c v ≠ c b.tip := by
  by_cases e : v = s.drop j
  · rw [e,o.omitted]
    exact (o.all_free o.has _ o.geom.tip).symm
  exact (o.pr (o.geom.joined v ((o.face _).mpr ⟨m,e⟩))).symm

theorem inject {v w : Nat} (mv : v ∈ s.q :: s.T) (mw : w ∈ s.q :: s.T)
    (eq : (c v).val = (c w).val) : v = w := by
  apply Classical.byContradiction
  intro ne
  apply o.pr _ (Fin.ext eq)
  rcases List.mem_cons.mp mv with rfl | hv <;> rcases List.mem_cons.mp mw with rfl | hw
  · contradiction
  · exact s.geo.joined _ hw
  · exact o.sg.symm (s.geo.joined _ hv)
  exact s.geo.face.pair hv hw ne

end Obstacle

noncomputable def lookup (s : GoodBag.Layout Z rank i) (c : Coloring n)
    (b : Full) (x : Nat) : Nat :=
  if e : ∃ v ∈ s.q :: s.T, (c v).val = x then e.choose else b.tip

abbrev indices (c : Coloring n) (b : Full) := b.face.map fun v => (c v).val

namespace Obstacle
variable (o : s.Obstacle c h j b)
include o

theorem back {v : Nat} (m : v ∈ s.q :: s.T) :
    lookup s c b (c v).val = v := by
  have e : ∃ w ∈ s.q :: s.T, (c w).val = (c v).val := ⟨v,m,rfl⟩
  rw [lookup,dif_pos e]
  exact o.inject e.choose_spec.1 m e.choose_spec.2

theorem at_h : lookup s c b h.val = s.drop j := by
  rw [← o.omitted]
  exact o.back (.tail _ (s.seat _ o.has))

theorem at_tip : lookup s c b (c b.tip).val = b.tip := by
  have no : ¬∃ w ∈ s.q :: s.T, (c w).val = (c b.tip).val := by
    rintro ⟨w,m,e⟩
    exact o.bag_ne _ m (Fin.ext e)
  rw [lookup,dif_neg no]

theorem decode {x : Nat} (hx : x ∈ indices c b) :
    lookup s c b x ∈ b.face ∧ (c (lookup s c b x)).val = x := by
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hx
  rw [o.back ((o.face _).mp m).1]
  exact ⟨m,rfl⟩

theorem blocked {k : I} {y : Fin n} {f : Full} {V : List Nat} {H : Table}
    (hf : (Z k).full = some f)
    (rows : ∀ v ∈ f.face, H (c v).val = row G d v)
    (code : ∀ v ∈ f.face, d v = c v ∧ v ∈ s.q :: s.T)
    (sets : ∀ x, x ∈ V ↔ ∃ v ∈ f.face, (c v).val = x)
    (bad : exceptional (Z k) d y) :
    Blocked V V H (fun v => region G d (strict (Z k) f.tip) (lookup s c b v)) y.val := by
  obtain ⟨g,hg,_,_,_,fail,_⟩ := bad
  have eg := Option.some.inj (hg.symm.trans hf)
  subst g
  intro x hx
  obtain ⟨u,mu,rfl⟩ := (sets x).mp hx
  obtain ⟨v,mv,kill⟩ := fail _ mu
  refine ⟨(c v).val,(sets _).mpr ⟨v,mv,rfl⟩,?_⟩
  dsimp only
  rw [rows _ mv,o.back (code v mv).2,← replacement_row,← (code u mu).1]
  exact Classical.byContradiction fun ne => kill (odd_iff.mpr ne)

end Obstacle


namespace Obstacle

noncomputable def state (o : s.Obstacle c h j b) : State where
  T := indices c b
  h := h.val
  β := (c b.tip).val
  H := fun x => row G c (lookup s c b x)
  D := fun x => region G c (strict (Z j) b.tip) (lookup s c b x)
  nd := by
    apply List.pairwise_map.mpr
    exact o.geom.face.nodup.imp_of_mem fun hv hw ne e =>
      ne (o.inject ((o.face _).mp hv).1 ((o.face _).mp hw).1 e)
  h_out := by
    intro m
    obtain ⟨v,mv,e⟩ := List.mem_map.mp m
    exact o.properties.1 v mv (Fin.ext e)
  β_out := by
    intro m
    obtain ⟨v,mv,e⟩ := List.mem_map.mp m
    exact o.bag_ne _ ((o.face _).mp mv).1 (Fin.ext e)
  diff := fun e => o.all_free o.has _ o.geom.tip (Fin.ext e)
  nz := fun _ m => odd_iff.mp (o.front _ ((o.face _).mp (o.decode m).1).1)
  a_nz := by
    rw [o.at_h]
    exact odd_iff.mp (o.front _ (.tail _ (s.seat _ o.has)))
  proper := by
    intro x m
    exact (congrArg (row G c (lookup s c b x)) (o.decode m).2.symm).trans
      (own_false o.pr _)
  q_zero := by rw [o.at_tip]; exact o.properties.2.1
  q_split := by
    intro x m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    rw [o.at_tip,o.properties.2.1,odd_inside o.sg o.geom.face o.pr
      (o.geom.old o.sg) o.properties.2.1 mv]
    rfl
  a_misses := by
    intro x _
    rw [o.at_h]
    apply parity_of_false
    intro y _ e
    simp only [Bool.and_eq_true,strict] at e
    exact s.unseen _ o.has _ e.1.1.1 e.1.2
  blocked := o.blocked o.full
    (fun v mv => by rw [o.back ((o.face _).mp mv).1])
    (fun v mv => ⟨rfl,((o.face _).mp mv).1⟩) (fun _ => List.mem_map) o.bad

variable (o : s.Obstacle c h j b)
include o

theorem code {v : Nat} (m : v ∈ s.q :: s.T) : (c v).val ∈ o.state.M := by
  by_cases e : v = s.drop j
  · rw [e,o.omitted]
    exact .head _
  exact .tail _ (List.mem_map.mpr ⟨v,(o.face _).mpr ⟨m,e⟩,rfl⟩)

theorem aux_face {f : Full} (clash : l ≠ j) (ml : l ∈ s.L) (hf : (Z l).full = some f) (x : Nat) :
    x ∈ o.state.face (c (s.drop l)).val ↔ ∃ v ∈ f.face, (c v).val = x := by
  have eq := (s.shape l ml f hf).2
  have a := s.seat _ o.has
  have r := s.seat _ ml
  constructor
  · intro m
    rcases List.mem_cons.mp m with e | no
    · exact ⟨s.drop j,(eq _).mpr ⟨.tail _ a,
        fun same => clash (s.unique _ ml _ o.has same.symm)⟩,
        (congrArg Fin.val o.omitted).trans e.symm⟩
    obtain ⟨ne,hx⟩ := o.state.nd.mem_erase_iff.mp no
    obtain ⟨v,mv,ev⟩ := List.mem_map.mp hx
    refine ⟨v,(eq _).mpr ⟨((o.face _).mp mv).1,?_⟩,ev⟩
    intro e
    subst v
    exact ne ev.symm
  rintro ⟨v,mv,rfl⟩
  obtain ⟨mem,ne⟩ := (eq _).mp mv
  rcases List.mem_cons.mp (o.code mem) with h1 | h2
  · exact List.mem_cons.mpr (.inl h1)
  exact .tail _ (o.state.nd.mem_erase_iff.mpr
    ⟨fun e => ne (o.inject mem (.tail _ r) e),h2⟩)


/-- The first call is L before a repair, or the auxiliary branch after
L is complete. The other calls keep the old missing colour h. -/
theorem schedule {k : I} (ml : l ∈ s.L) (ne : l ≠ j)
    (pr : Proper G d) (fix : ∀ v, (Z j).inside v = false → (Z l).inside v = false → d v = c v)
    (frontD : goodOn G d (s.q :: s.T)) (first : permissible (Z k) d)
    (mode : (k = j ∧ stable (Z l) d) ∨
      (k = l ∧ ∀ v, (Z j).inside v = true → OddAt G d v)) :
    Nonempty (Step Z rank i c) := by
  classical
  let L := s.L.erase j
  let K := if k = j then L else L.erase l
  have mk : k ∈ s.L := mode.elim (fun e => e.1.symm ▸ o.has) (fun e => e.1.symm ▸ ml)
  have nd : L.Nodup := s.nd.erase _
  have sub (r : I) (m : r ∈ K) : r ∈ L := by
    unfold K at m
    split at m
    · exact m
    exact List.mem_of_mem_erase m
  have nk : k ∉ K := by
    intro m
    rcases mode with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (s.nd.mem_erase_iff.mp (sub _ m)).1 rfl
    rw [show K = L.erase k by simp [K,ne]] at m
    exact (nd.mem_erase_iff.mp m).1 rfl
  have distinct : (k :: K).Nodup := by
    refine List.nodup_cons.mpr ⟨nk,?_⟩
    unfold K
    split <;> first | exact nd | exact nd.erase _
  have included : k :: K ⊆ s.L := by
    intro r m
    rcases List.mem_cons.mp m with rfl | m
    · exact mk
    exact List.mem_of_mem_erase (sub r m)
  have old (v : Nat) (hv : (Z i).inside v = false) : d v = c v := by
    have out (r : I) (mr : r ∈ s.L) : (Z r).inside v = false := by
      apply Bool.eq_false_iff.mpr
      intro g
      exact Bool.eq_false_iff.mp hv ((Bool.and_eq_true ..).mp (s.inside _ mr _ g)).1
    exact fix v (out _ o.has) (out _ ml)
  refine ⟨⟨d,s.q :: s.T,k :: K,pr,old,fun _ m => s.common _ (included m),
    distinct.imp_of_mem (fun a b => s.separate _ (included a) _ (included b)),
    fun _ m _ g => ((Bool.and_eq_true ..).mp (s.inside _ (included m) _ g)).1,
    fun _ m => s.smaller _ (included m),frontD,?_,first,?_⟩⟩
  · intro v hv uncovered
    rcases hv with bd | inn
    · by_cases ht : v ∈ s.T
      · exact frontD v (.tail _ ht)
      exact transport (R := fun y => (Z i).inside y = true) o.sg
        (fun _ _ hin out edge => s.geo.attach hin (Bool.eq_false_iff.mpr out) edge)
        (fun y out => old y (Bool.eq_false_iff.mpr out))
        (Bool.eq_false_iff.mp ((Z i).disjoint v bd)) ht (o.good v bd)
    by_cases e : v = s.q
    · rw [e]; exact frontD _ (.head _)
    obtain ⟨r,mr,vr⟩ := s.cover v (by simp [strict,inn,e])
    have rk : r ≠ k := fun eq => uncovered ⟨_,List.mem_cons.mpr (.inl eq),vr⟩
    rcases mode with ⟨rfl,_⟩ | ⟨rfl,done⟩
    · have rm : r ∈ K := by
        rw [show K = L by simp [K]]
        exact s.nd.mem_erase_iff.mpr ⟨rk,mr⟩
      exact (uncovered ⟨r,.tail _ rm,vr⟩).elim
    by_cases same : r = j
    · exact done _ (same ▸ vr)
    have tail : r ∈ K := by
      rw [show K = L.erase k by simp [K,ne]]
      exact nd.mem_erase_iff.mpr ⟨rk,s.nd.mem_erase_iff.mpr ⟨same,mr⟩⟩
    exact (uncovered ⟨r,.tail _ tail,vr⟩).elim
  intro r m
  obtain ⟨rj,mr⟩ := s.nd.mem_erase_iff.mp (sub r m)
  by_cases rl : r = l
  · subst r
    rcases mode with ⟨_,st⟩ | ⟨rfl,_⟩
    · exact st
    exact (nk m).elim
  refine ⟨h,?_,?_⟩
  · intro v hv
    rw [fix v (s.separate _ mr _ o.has rj v hv) (s.separate _ mr _ ml rl v hv)]
    exact o.all_free mr v hv
  intro f hf
  have ma : s.drop j ∈ s.q :: s.T := .tail _ (s.seat _ o.has)
  have out (a : I) (m : a ∈ s.L) : (Z a).inside (s.drop j) = false :=
    (Z a).disjoint _ (by rw [s.common _ m]; exact ma)
  exact ⟨_,((s.shape _ mr _ hf).2 _).mpr ⟨ma,
    fun e => rj (s.unique _ mr _ o.has e.symm)⟩,
    by rw [s.common _ mr]; exact ma,(fix _ (out _ o.has) (out _ ml)).trans o.omitted⟩

end Obstacle


/-- The data of a local modification. The Boolean e uses vertex names. -/
structure Move (o : s.Obstacle c h j b) (l : I) (d : Coloring n)
    (x : Nat) (e : Nat → Bool) : Prop where
  aux : l ∈ s.L
  ne : l ≠ j
  pr : Proper G d
  fixed : ∀ v, (Z l).inside v = false → d v = c v
  pres : row G d (s.drop j) = row G c (s.drop j)
  hit : ∃ v ∈ b.face, e v = true
  rows : ∀ v ∈ b.face, row G d v = change (row G c v) h.val x (e v)

namespace Move

variable {o : s.Obstacle c h j b} {x : Nat} {e : Nat → Bool}
    (m : Move o l d x e)

noncomputable def marks (s : GoodBag.Layout Z rank i) (c : Coloring n) (h : Fin n)
    (b : Full) (e : Nat → Bool) (v : Nat) :=
  if v = h.val ∨ v = (c b.tip).val then false else e (lookup s c b v)

include m

theorem front_fixed (v : Nat) (hv : v ∈ s.q :: s.T) : d v = c v :=
  m.fixed v ((Z l).disjoint _ (by rw [s.common _ m.aux]; exact hv))

theorem inside_fixed (v : Nat) (hv : (Z j).inside v = true) : d v = c v :=
  m.fixed v (s.separate _ o.has _ m.aux m.ne.symm v hv)

omit m in
theorem marks_at (o : s.Obstacle c h j b) (e : Nat → Bool) {v : Nat} (hv : v ∈ b.face) : marks s c h b e (c v).val = e v := by
  have hh : (c v).val ≠ h.val := fun he => o.properties.1 _ hv (Fin.ext he)
  have ht : (c v).val ≠ (c b.tip).val := fun he =>
    o.bag_ne _ ((o.face _).mp hv).1 (Fin.ext he)
  simp [marks,hh,ht,o.back ((o.face _).mp hv).1]

theorem some_mark : ∃ v ∈ o.state.T, marks s c h b e v = true := by
  obtain ⟨v,hv,eq⟩ := m.hit
  exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,(marks_at o e hv).trans eq⟩

theorem after (v : Nat) (hv : v ∈ s.q :: s.T) :
    o.state.aux x (marks s c h b e) (c v).val = row G d v := by
  change change (row G c (lookup s c b (c v).val)) h.val x _ = _
  rw [o.back hv]
  by_cases eq : v = s.drop j
  · subst v
    rw [m.pres,o.omitted]
    simp [marks,change]
  have vf := (o.face _).mpr ⟨hv,eq⟩
  rw [marks_at o e vf,m.rows _ vf]

theorem zero : row G d b.tip = Blockers.zero := by
  have same : row G d b.tip = row G c b.tip := by
    funext y
    unfold row
    congr 1
    funext v
    cases edge : G.edge b.tip v with
    | false => simp
    | true =>
      cases hv : (Z j).inside v with
      | true => rw [m.inside_fixed _ hv]
      | false =>
        have mem := o.geom.attach o.geom.tip hv edge
        rw [m.front_fixed _ ((o.face _).mp mem).1]
  exact same.trans o.properties.2.1

theorem clear (v : Nat) (hv : (Z j).inside v = true) : d v ≠ h := by
  rw [m.inside_fixed _ hv]
  exact o.all_free o.has v hv

theorem unchanged (v y : Nat) : region G d (strict (Z j) b.tip) v y =
    region G c (strict (Z j) b.tip) v y := by
  unfold region
  congr 1
  funext u
  cases g : strict (Z j) b.tip u with
  | false => simp
  | true => rw [m.inside_fixed _ ((Bool.and_eq_true ..).mp g).1]

theorem repair {z : Nat} (mz : z ∈ o.state.T)
    (safe : ∀ v ∈ o.state.M, o.state.repair x z (marks s c h b e) v ≠ Blockers.zero) :
    ∃ f : Coloring n, Proper G f ∧
      (∀ u, (Z j).inside u = false → f u = d u) ∧
      (∀ u, (Z j).inside u = true → OddAt G f u) ∧ goodOn G f (s.q :: s.T) ∧
      ∀ v ∈ s.q :: s.T, o.state.repair x z (marks s c h b e) (c v).val = row G f v := by
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mz
  have absent (v : Nat) (hv : v ∈ b.face) : d v ≠ h := by
    rw [m.front_fixed _ ((o.face _).mp hv).1]
    exact o.properties.1 _ hv
  obtain ⟨pr,fixed,_,done⟩ :=
    universal_repair o.sg o.geom o.properties.2.2.2 m.pr absent m.clear m.zero mt
  let f := trial (Z j) b.tip d h t
  have rows (v : Nat) (mv : v ∈ s.q :: s.T) :
      o.state.repair x (c t).val (marks s c h b e) (c v).val = row G f v := by
    change change (o.state.aux x (marks s c h b e) (c v).val) h.val (c t).val
      (region G c (strict (Z j) b.tip) (lookup s c b (c v).val) (c t).val) =
      row G (replace d (strict (Z j) b.tip) (d t).val h) v
    rw [o.back mv,m.after _ mv,replacement_row,m.front_fixed _ ((o.face _).mp mt).1,m.unchanged]
  refine ⟨f,pr,fun u hu => fixed u (by simp [strict,hu]),done,?_,rows⟩
  intro v mv
  apply odd_iff.mpr
  rw [← rows _ mv]
  exact safe _ (o.code mv)

end Move


namespace Obstacle
variable (o : s.Obstacle c h j b)
include o

/-- Change II. The auxiliary recolouring may use h; its new omitted
colour is certified directly by stability. The affected rows are given
in vertex coordinates, with no assumption about a blocking permutation. -/
theorem changeII (ml : l ∈ s.L) (ne : l ≠ j)
    (pr : Proper G d) (fixed : ∀ v, (Z l).inside v = false → d v = c v)
    (st : stable (Z l) d) (pres : row G d (s.drop j) = row G c (s.drop j))
    {x : Nat} (nx : x ≠ h.val) (e : Nat → Bool)
    (hit : ∃ v ∈ b.face, e v = true)
    (rows : ∀ v ∈ b.face, row G d v = change (row G c v) h.val x (e v)) :
    Nonempty (Step Z rank i c) := by
  have m : Move o l d x e := ⟨ml,ne,pr,fixed,pres,hit,rows⟩
  have ea : Move.marks s c h b e o.state.h = false := by
    change Move.marks s c h b e h.val = false
    simp [Move.marks]
  have eq : Move.marks s c h b e o.state.β = false := by
    change Move.marks s c h b e (c b.tip).val = false
    simp [Move.marks]
  rcases o.state.second_change nx ea eq m.some_mark with
    ⟨safe,_,no⟩ | ⟨xm,_,_,_,_,safe⟩
  · have frontD : goodOn G d (s.q :: s.T) := by
      intro v mv
      apply odd_iff.mpr
      rw [← m.after _ mv]
      exact safe _ (o.code mv)
    refine o.schedule ml ne pr (fun v _ out => fixed v out) frontD
      (k := j) ⟨h,m.clear,?_⟩ (.inl ⟨rfl,st⟩)
    intro bad
    apply no
    exact o.blocked o.full (fun v hv => m.after _ ((o.face _).mp hv).1)
      (fun v hv => ⟨m.front_fixed _ ((o.face _).mp hv).1,((o.face _).mp hv).1⟩)
      (fun _ => List.mem_map) bad
  obtain ⟨f,pf,out,done,frontF,_⟩ := m.repair xm safe
  refine o.schedule ml ne pf (fun v a w => (out v a).trans (fixed v w)) frontF
    (k := l) (stable.now (st.move ?_)) (.inr ⟨rfl,done⟩)
  intro v hv
  apply out
  rcases hv with hv | hv
  · exact s.separate _ ml _ o.has ne _ hv
  rw [s.common _ ml] at hv
  exact (Z j).disjoint _ (by rw [s.common _ o.has]; exact hv)


/-- For Change I the whole auxiliary region need not be clear of h on
its boundary. Only vertices actually coloured β have to avoid a. -/
theorem changeI_proper (ml : l ∈ s.L)
    (avoid : ∀ v, (Z l).inside v = true → G.Adj (s.drop j) v → c v ≠ c b.tip) :
    Proper G (replace c (Z l).inside (c b.tip).val h) := by
  let R := fun v => (Z l).inside v && decide (c v = c b.tip)
  have clear : Clear G c R h := by
    intro v w hv edge eq
    simp only [R,Bool.and_eq_true,decide_eq_true_eq] at hv
    cases hw : (Z l).inside w with
    | true => exact o.all_free ml w hw eq
    | false =>
      have mw := (Z l).separate hv.1 hw edge
      rw [s.common _ ml] at mw
      have same := o.inject mw (.tail _ (s.seat _ o.has))
        (congrArg Fin.val (eq.trans o.omitted.symm))
      subst w
      exact avoid v hv.1 (o.sg.symm edge) hv.2
  have eq : replace c (Z l).inside (c b.tip).val h = replace c R (c b.tip).val h := by
    funext v
    simp [replace,R,Fin.val_inj]
  rw [eq]
  exact proper_replace o.sg o.pr clear _

/-- Change I. A new odd β count in any part of the exceptional
separator suffices. No odd-count, nonexceptionality or stability
assumption is imposed on the resulting colouring. -/
theorem changeI (ml : l ∈ s.L) (ne : l ≠ j) (size : 3 ≤ b.face.length)
    (avoid : ∀ v, (Z l).inside v = true → G.Adj (s.drop j) v → c v ≠ c b.tip)
    (hit : ∃ v ∈ b.face, region G c (Z l).inside v (c b.tip).val = true) :
    Nonempty (Step Z rank i c) := by
  let d := replace c (Z l).inside (c b.tip).val h
  let e := fun v => region G c (Z l).inside v (c b.tip).val
  have off : e (s.drop j) = false := by
    apply parity_of_false
    intro v _ hv
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at hv
    exact avoid v hv.1.1 hv.1.2 hv.2
  have pres : row G d (s.drop j) = row G c (s.drop j) := by
    unfold d
    rw [replacement_row,show region G c (Z l).inside (s.drop j) (c b.tip).val = false from off]
    rfl
  have m : Move o l d (c b.tip).val e :=
    ⟨ml,ne,o.changeI_proper ml avoid,fun _ out => outside out,pres,hit,
     fun v _ => replacement_row G c _ _ _ v⟩
  have big : 3 ≤ o.state.T.length := by
    change 3 ≤ (indices c b).length
    simpa only [indices,List.length_map] using size
  have rmem : s.drop l ∈ b.face := (o.face _).mpr
    ⟨.tail _ (s.seat _ ml),fun eq => ne (s.unique _ ml _ o.has eq)⟩
  have mr : (c (s.drop l)).val ∈ o.state.T := List.mem_map.mpr ⟨_,rmem,rfl⟩
  have er : Move.marks s c h b e (c (s.drop l)).val = false := by
    rw [Move.marks_at o e rmem]
    apply parity_of_false
    intro v _ hv
    simp only [Bool.and_eq_true] at hv
    exact s.unseen _ ml _ hv.1.1 hv.1.2
  have ea : Move.marks s c h b e o.state.h = false := by
    change Move.marks s c h b e h.val = false
    simp [Move.marks]
  have eq : Move.marks s c h b e o.state.β = false := by
    change Move.marks s c h b e (c b.tip).val = false
    simp [Move.marks]
  obtain ⟨_,_,_,_,z,mz,_,_,_,_,safe,no⟩ :=
    o.state.first_change big mr er ea eq m.some_mark
  obtain ⟨f,pf,out,done,frontF,rows⟩ := m.repair mz safe
  refine o.schedule ml ne pf (fun v a w => (out v a).trans (m.fixed v w)) frontF
    (k := l) ⟨c b.tip,?_,?_⟩ (.inr ⟨rfl,done⟩)
  · intro v hv ec
    rw [out _ (s.separate _ ml _ o.has ne v hv)] at ec
    have diff : h.val ≠ (c b.tip).val := o.state.diff.symm
    exact Separator.omitted (c := c) hv diff (congrArg Fin.val ec)
  intro bad
  obtain ⟨g,hg,_⟩ := id bad
  have sub (v : Nat) (hv : v ∈ g.face) := ((s.shape _ ml _ hg).2 v |>.mp hv).1
  have code (v : Nat) (hv : v ∈ g.face) : f v = c v ∧ v ∈ s.q :: s.T := by
    have mem := sub v hv
    have outj : (Z j).inside v = false :=
      (Z j).disjoint _ (by rw [s.common _ o.has]; exact mem)
    exact ⟨(out v outj).trans (m.front_fixed _ mem),mem⟩
  apply no
  exact o.blocked hg (fun v hv => rows _ (sub v hv)) code (o.aux_face ne ml hg) bad

end Obstacle

theorem Present.obstacleData (present : s.Present c h j l b u)
    (sg : Simple G) (pr : Proper G c) (good : goodOn G c (Z i).boundary)
    (free : ∀ v, (Z i).inside v = true → c v ≠ h) :
    s.Obstacle c h j b :=
  ⟨sg,pr,good,free,present.has,present.omitted,present.full,present.obstacle⟩

end KTreeGraph.GoodBag.Layout
