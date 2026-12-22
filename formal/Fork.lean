import GoodBag

/-! A bag may have zero or one occupied outgoing face. A zero tip with
no successful replacement then has a missing blocker. In the other
potentially difficult case, a blocked successor would require a second
outgoing direction supplying another copy of its tip colour. -/
namespace KTreeGraph.GoodBag.Layout
open Composition Separator FullBag Blockers
variable {G : Graph} {I : Type} {Z : I → Zone G} {rank : I → Nat}
    {i : I} {n : Nat} {c d : Coloring n} {h : Fin n}
    (s : GoodBag.Layout Z rank i)

theorem qnot (sg : Simple G) : s.q ∉ s.T := by
  intro m
  exact (sg.ends (s.geo.joined s.q m)).2.2 rfl

theorem qface (sg : Simple G) {j : I} (hj : j ∈ s.L)
    {b : Full} (hb : (Z j).full = some b) : s.q ∈ b.face :=
  ((s.shape _ hj _ hb).2 _).mpr ⟨.head _, fun e =>
    s.qnot sg (e.symm ▸ s.seat _ hj)⟩

theorem plan (sg : Simple G) {a : Nat} (ha : a ∈ s.T) :
    ∃ K, (∀ j, j ∈ K ↔ j ∈ s.L) ∧ FullBag.Layout Z rank i s.T s.q a K := by
  classical
  have order : ∃ K : List I, K.Nodup ∧ (∀ j, j ∈ K ↔ j ∈ s.L) ∧
      ∀ j ∈ K.tail, a ≠ s.drop j := by
    by_cases ex : ∃ j ∈ s.L, a = s.drop j
    · obtain ⟨j,hj,eq⟩ := ex
      refine ⟨j :: s.L.erase j, List.nodup_cons.mpr
        ⟨fun m => (s.nd.mem_erase_iff.mp m).1 rfl,s.nd.erase j⟩,?_,?_⟩
      · intro l
        rw [List.mem_cons,s.nd.mem_erase_iff]
        by_cases e : l = j
        · simp [e,hj]
        simp [e]
      intro l hl e
      obtain ⟨ne,mem⟩ := s.nd.mem_erase_iff.mp (show l ∈ s.L.erase j from hl)
      exact ne (s.unique l mem j hj (e.symm.trans eq))
    exact ⟨s.L,s.nd,fun _ => Iff.rfl,fun j hj e =>
      ex ⟨j, List.mem_of_mem_tail hj,e⟩⟩
  obtain ⟨K,nd,mem,keep⟩ := order
  refine ⟨K,mem,fun j m => s.common j ((mem j).mp m),
    nd.imp_of_mem (fun mj ml ne => s.separate _ ((mem _).mp mj) _ ((mem _).mp ml) ne),
    ?_,?_,fun j hj => s.smaller j ((mem j).mp hj),?_⟩
  · intro j hj
    have mj := (mem j).mp hj
    refine ⟨s.inside j mj,?_⟩
    intro b hb
    have sh := s.shape _ mj _ hb
    exact ⟨sh.1.face,s.qface sg mj hb,fun u hu => ((sh.2 u).mp hu).1⟩
  · intro u hu
    obtain ⟨j,hj,m⟩ := s.cover u hu
    exact ⟨_, (mem j).mpr hj, m⟩
  intro j hj b hb
  have mj := (mem j).mp (List.mem_of_mem_tail hj)
  exact ((s.shape _ mj _ hb).2 _).mpr ⟨.tail _ ha,keep j hj⟩

/-- Finish a full step without any requirement on missing colours in outside zones. -/
theorem close (sg : Simple G) (good : goodOn G c (Z i).boundary)
    (pr : Proper G d) (fixed : ∀ u, (Z i).inside u = false → d u = c u)
    (front : goodOn G d (s.q :: s.T))
    {K : List I} (mem : ∀ j, j ∈ K ↔ j ∈ s.L)
    (sep : Apart Z K) (ord : Ordered Z d K) : Nonempty (Step Z rank i c) := by
  refine ⟨⟨d, s.q :: s.T, K, pr, fixed, fun j m => s.common j ((mem j).mp m),
    sep, ?_, fun j m => s.smaller j ((mem j).mp m), front, ?_, ord⟩⟩
  · intro j hj u hu
    exact (Bool.and_eq_true _ _ |>.mp (s.inside j ((mem j).mp hj) u hu)).1
  intro u hu uncov
  rcases hu with bd | inn
  · by_cases ht : u ∈ s.T
    · exact front u (.tail _ ht)
    exact transport (R := fun y => (Z i).inside y = true) sg
      (fun _ _ hin out edge => s.geo.attach hin (Bool.eq_false_iff.mpr out) edge)
      (fun y out => fixed y (Bool.eq_false_iff.mpr out))
      (Bool.eq_false_iff.mp ((Z i).disjoint u bd)) ht (good u bd)
  by_cases e : u = s.q
  · rw [e]; exact front _ (.head _)
  obtain ⟨j,hj,m⟩ := s.cover u (by simp [strict,inn,e])
  exact (uncov ⟨_,(mem j).mpr hj,m⟩).elim

/-- An exceptional successor forces an additional neighbour of q of the
successor tip colour. This is a vertex assertion, not a row assumption. -/
theorem second (sg : Simple G) (pr : Proper G c)
    (good : goodOn G c (s.q :: s.T))
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    {j : I} (hj : j ∈ s.L) (dropH : c (s.drop j) = h) (bad : exceptional (Z j) c h) :
    ∃ b, (Z j).full = some b ∧
      ∃ l ∈ s.L, l ≠ j ∧ ∃ u, (Z l).inside u = true ∧ G.Adj s.q u ∧ c u = c b.tip := by
  have hex := bad
  obtain ⟨b,hb,_,_,_,_,univ⟩ := hex
  obtain ⟨g,shape⟩ := s.shape _ hj _ hb
  have qm := s.qface sg hj hb
  have qt := sg.symm (g.joined s.q qm)
  have nt : c b.tip ≠ h := free b.tip ((Bool.and_eq_true ..).mp (s.inside _ hj _ g.tip)).1
  have off (v) (hv : v ∈ b.face) : c v ≠ c b.tip := (pr (g.joined v hv)).symm
  have hit : row G c s.q (c b.tip).val = false := by
    apply Bool.eq_false_iff.mpr
    intro mark
    apply (exclude_by_coordinate (Y := Z j) (a := h) pr mark (fun e => nt (Fin.ext e)) _ bad)
    intro y hy
    have e := Option.some.inj (hy.symm.trans hb)
    subst y
    exact ⟨g.face,qm,fun v hv => good _ ((shape v).mp hv).1,
      fun v hv eq => off v hv (Fin.ext eq)⟩
  have ex : ∃ u, G.Adj s.q u ∧ c u = c b.tip ∧ u ≠ b.tip := by
    apply Classical.byContradiction
    intro no
    have count : multiplicity G c s.q (c b.tip) = 1 := by
      unfold multiplicity
      have eq : (fun y => G.edge s.q y && (c y == c b.tip)) = (fun y => y == b.tip) := by
        funext y
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true,beq_iff_eq]
        exact ⟨fun ⟨e,u⟩ => Classical.byContradiction fun ne => no ⟨y,e,u,ne⟩,
          fun e => e.symm ▸ And.intro qt rfl⟩
      rw [eq,← List.count_eq_countP,sg.nodup.count,if_pos (sg.ends qt).2.1]
    have := (row_at G c s.q (c b.tip)).mpr (by rw [count])
    simp [hit] at this
  obtain ⟨u,e,col,ne⟩ := ex
  have inD : strict (Z i) s.q u = true := by
    cases val : strict (Z i) s.q u with
    | true => rfl
    | false =>
      have m := (s.geo.old sg u).mp ⟨e,val⟩
      by_cases diff : u = s.drop j
      · subst u; exact (nt (col.symm.trans dropH)).elim
      exact (off u ((shape u).mpr ⟨.tail _ m,diff⟩) col).elim
  obtain ⟨l,hl,lu⟩ := s.cover u inD
  refine ⟨b,hb,l,hl,?_,u,lu,e,col⟩
  intro eq
  subst l
  exact pr (univ u lu ne) col
def Double : Prop := ∃ j ∈ s.L, ∃ l ∈ s.L, l ≠ j

theorem two_needed (nonempty : ∃ a, a ∈ s.T)
    (block : AllBlocked (Z i) s.T s.q c h) : s.Double := by
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨_,π,f,_,rows⟩ := block
  have visible (v) (hv : v ∈ s.T) : ∃ j ∈ s.L, ∃ u, (Z j).inside u = true ∧ G.Adj v u := by
    apply Classical.byContradiction
    intro no
    have zero : region G c (strict (Z i) s.q) v (π v) = false := by
      apply parity_of_false
      intro u _ hu
      simp only [Bool.and_eq_true] at hu
      obtain ⟨j,hj,inside⟩ := s.cover u hu.1.1
      exact no ⟨j,hj,u,inside,hu.1.2⟩
    rw [(rows v hv).2.2] at zero
    contradiction
  obtain ⟨j,hj,_⟩ := visible a ha
  obtain ⟨l,hl,u,hu,e⟩ := visible (s.drop j) (s.seat _ hj)
  exact ⟨j,hj,l,hl,fun eq => s.unseen j hj u (eq ▸ hu) e⟩

structure Present (c : Coloring n) (h : Fin n) (j l : I) (b : Full) (u : Nat) : Prop where
  has : j ∈ s.L
  aux : l ∈ s.L
  different : l ≠ j
  omitted : c (s.drop j) = h
  full : (Z j).full = some b
  obstacle : exceptional (Z j) c h
  vertex : (Z l).inside u = true
  edge : G.Adj s.q u
  color : c u = c b.tip

theorem present_or_step (sg : Simple G) (p : Proper G c)
    (good : goodOn G c (Z i).boundary)
    (free : ∀ u, (Z i).inside u = true → c u ≠ h)
    {a : Nat} (ha : a ∈ s.T) (ca : c a = h) :
    Nonempty (Step Z rank i c) ∨ ∃ j l b u, s.Present c h j l b u := by
  have tip : OddAt G c s.q := by
    apply sg.oddAt_of_unique (s.geo.joined _ ha)
    intro v e same
    have out : (Z i).inside v = false := Bool.eq_false_iff.mpr fun yes => free _ yes (same.trans ca)
    have m := s.geo.attach s.geo.tip out e
    exact Classical.byContradiction fun ne => p (s.geo.face.pair m ha ne) same
  have front : goodOn G c (s.q :: s.T) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | m
    · exact tip
    exact good _ (s.geo.boundary m)
  by_cases bad : ∃ j ∈ s.L, exceptional (Z j) c h
  · obtain ⟨j,hj,ex⟩ := bad
    have eq : a = s.drop j := by
      obtain ⟨b,hb,_,absent,_⟩ := ex
      exact Classical.byContradiction fun ne =>
        absent a (((s.shape j hj b hb).2 a).mpr ⟨.tail _ ha,ne⟩) ca
    have ce : c (s.drop j) = h := eq ▸ ca
    obtain ⟨b,hb,l,hl,ne,u,hu,e,col⟩ := s.second sg p front free hj ce ex
    exact .inr ⟨j,l,b,u,hj,hl,ne,ce,hb,ex,hu,e,col⟩
  left
  obtain ⟨K,mem,lay⟩ := s.plan sg ha
  refine s.close sg good p (fun _ _ => rfl) front mem lay.apart ?_
  have avoid (j : I) (hj : j ∈ K) (u) (hu : (Z j).inside u = true) : c u ≠ h :=
    free _ ((Bool.and_eq_true ..).mp (s.inside j ((mem j).mp hj) u hu)).1
  cases K with
  | nil => trivial
  | cons j L =>
    refine ⟨⟨h,avoid j (.head _),fun ex => bad ⟨j,(mem j).mp (.head _),ex⟩⟩,?_⟩
    intro l hl
    refine ⟨h,avoid l (.tail _ hl),?_⟩
    intro b hb
    exact ⟨a,lay.delayed l hl b hb,by rw [lay.common l (.tail _ hl)]; exact .tail _ ha,ca⟩

def HardZero (c : Coloring n) (h : Fin n) : Prop :=
    s.Double ∧ (∀ v ∈ s.T, c v ≠ h) ∧ row G c s.q = zero ∧
    AllBlocked (Z i) s.T s.q c h ∧
    ∃ u, strict (Z i) s.q u = true ∧ ¬ G.Adj u s.q

theorem classify (sg : Simple G) (size : 3 ≤ s.T.length) (palette : n = s.T.length + 2)
    (ready : Ready (Z i) c) :
    Nonempty (Step Z rank i c) ∨
    ∃ h, (∀ u, (Z i).inside u = true → c u ≠ h) ∧ ¬exceptional (Z i) c h ∧
      (s.HardZero c h ∨ ∃ j l b u, s.Present c h j l b u) := by
  obtain ⟨p,good,h,free,ok⟩ := ready
  by_cases onFace : ∃ a ∈ s.T, c a = h
  · obtain ⟨a,ha,ca⟩ := onFace
    exact (s.present_or_step sg p good free ha ca).imp_right fun z => ⟨h,free,ok,.inr z⟩
  have absent : ∀ v ∈ s.T, c v ≠ h := fun v hv e => onFace ⟨v,hv,e⟩
  by_cases blank : row G c s.q = zero
  · have order (x) (hx : x ∈ s.T) : ∃ L, FullBag.Layout Z rank i s.T s.q x L := by
      obtain ⟨L,_,lay⟩ := s.plan sg hx
      exact ⟨L,lay⟩
    rcases step_or_obstruction sg s.geo p good absent free blank ok order with step | ⟨block,ex⟩
    · exact .inl step
    have ne : ∃ a, a ∈ s.T := ⟨s.T[0]'(by omega),List.getElem_mem _⟩
    exact .inr ⟨h,free,ok,.inl ⟨s.two_needed ne block,absent,blank,block,ex⟩⟩
  exact .inl (Scene.step ⟨s,h,sg,p,good,odd_iff.mpr blank,absent,free,size,palette⟩)

theorem single_step (sg : Simple G) (size : 3 ≤ s.T.length)
    (palette : n = s.T.length + 2) (thin : ¬s.Double) (ready : Ready (Z i) c) :
    Nonempty (Step Z rank i c) := by
  rcases s.classify sg size palette ready with step | ⟨_,_,_,zero | ⟨j,l,b,u,z⟩⟩
  · exact step
  · exact (thin zero.1).elim
  exact (thin ⟨j,z.has,l,z.aux,z.different⟩).elim
end KTreeGraph.GoodBag.Layout
