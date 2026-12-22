import Graph

/-!
Odd 4-colouring of finite 2-trees (Kashima and Ozeki, arXiv:2504.20573v1,
Theorem 4). This proof uses a finite edge-state induction, inspired by the ear,
hat and double hat in §3 of that paper. It does not require extracting those
subgraphs from the input.

Each edge has a state 0, 1, 2 or 3. For fixed distinct endpoint colours its
allowed moves are pairs of four-bit masks. A mask at a vertex is XORed into
that vertex's actual open-neighbourhood row. State 0 contributes zero. The
induction proves solvability for *all* symmetric state assignments. In the
application all edges have state 0, so every bit is just a neighbourhood
multiplicity modulo two.

For the last vertex v with older neighbours x,y, combine xv and vy into a
branch over xy, keeping only choices with nonzero row at v. Combine this
branch in parallel with the previous contribution on xy. In both operations,
a smaller list suffices when it is contained in the feasible list, or when the
feasible list can avoid any two prescribed endpoint values. The checks below
use kernel reduction on four colours and four states only. No bound on the
size or shape of the graph is used.
-/


namespace KTreeGraph.Two
abbrev C := Fin 4
abbrev R := BitVec 4
abbrev P := R × R
abbrev S := Fin 4

def unit (i : C) : R := 1 <<< i.val

def other (i j : C) := ([0,1,2,3] : List C).filter fun x => x != i && x != j

def moves (s : S) (i j : C) : List P :=
  let a := unit i
  let b := unit j
  let u := unit ((other i j)[0]?.getD 0)
  let v := unit ((other i j)[1]?.getD 0)
  let z := u ^^^ v
  match s.val with
  | 0 => [(0,0)]
  | 1 => [(u,u), (v,v)]
  | 2 => [(z,a^^^u), (z,a^^^v), (b^^^u,z), (b^^^v,z), (z,z)]
  | _ => [(b^^^z,a), (b^^^z,u), (b^^^z,v), (b,a^^^z), (u,a^^^z), (v,a^^^z), (b^^^z,a^^^z)]

def branch (s t : S) (i j : C) : List P :=
  (other i j).flatMap fun k =>
    (moves s i k).flatMap fun p =>
      ((moves t k j).filter fun q => unit i ^^^ unit j ^^^ p.2 ^^^ q.1 != 0).map fun q =>
        (unit k ^^^ p.1, unit k ^^^ q.2)

def parallel (l r : List P) : List P :=
  l.flatMap fun p => r.map fun q => (p.1 ^^^ q.1, p.2 ^^^ q.2)

/-- If the first pair fails on the left, two pairs avoiding its left value
have distinct right values. The second test is the reverse implication. -/
def good (l : List P) : Bool :=
  match l with
  | [] => false
  | p :: _ =>
    (l.any fun a => a.1 != p.1 && l.any fun b => b.1 != p.1 && b.2 != a.2) &&
    (l.any fun a => a.2 != p.2 && l.any fun b => b.2 != p.2 && b.1 != a.1)

def covers (l r : List P) : Bool :=
  r.all fun p => l.contains p

/-- Equal states below 3 advance to the next state. Otherwise the branch
can avoid arbitrary forbidden rows, so it may be represented by zero. -/
def reduce (s t : S) : S := if s = t ∧ s ≠ 3 then s+1 else 0

/-- In parallel, zero is neutral. Two ears can cancel. All other nonzero
pairs of states are flexible enough to be replaced by zero. -/
def join (s t : S) : S := if s = 0 then t else if t = 0 then s else 0

/-- Safe replacement in every surrounding pair of rows. The small relation
is used in the induction hypothesis. The large one is realised on the way back. -/
def Models (large small : List P) : Prop :=
  ∀ p ∈ small, ∀ x y : R, x ^^^ p.1 ≠ 0 → y ^^^ p.2 ≠ 0 →
    ∃ q ∈ large, x ^^^ q.1 ≠ 0 ∧ y ^^^ q.2 ≠ 0

private theorem of_covers {l r : List P} (h : covers l r = true) : Models l r := by
  simp only [covers, List.all_eq_true, List.contains_iff_mem] at h
  exact fun p hp _ _ a b => ⟨p, h p hp, a, b⟩

private theorem xor_ne (a b : R) : a ^^^ b ≠ 0 ↔ b ≠ a := by
  change a ^^^ b ≠ 0#4 ↔ _
  exact (not_congr BitVec.xor_eq_zero_iff).trans ne_comm

private theorem of_good {l r : List P} (h : good l = true) : Models l r := by
  cases l with
  | nil => contradiction
  | cons p ps =>
    simp only [good, Bool.and_eq_true, List.any_eq_true, bne_iff_ne] at h
    intro _ _ x y _ _
    simp only [xor_ne]
    by_cases e : p.1 = x
    · obtain ⟨a, ha, ea, b, hb, eb, f⟩ := h.1
      subst x
      by_cases g : a.2 = y
      · exact ⟨b, hb, eb, g ▸ f⟩
      · exact ⟨a, ha, ea, g⟩
    by_cases f : p.2 = y
    · obtain ⟨a, ha, ea, b, hb, eb, g⟩ := h.2
      subst y
      by_cases k : a.1 = x
      · exact ⟨b, hb, k ▸ g, eb⟩
      · exact ⟨a, ha, k, ea⟩
    exact ⟨p, .head _, e, f⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem branch_check : ∀ s t : S, ∀ i j : C, i ≠ j →
    (if reduce s t = 0 then good (branch s t i j) else
      covers (branch s t i j) (moves (reduce s t) i j)) = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem parallel_check : ∀ s t : S, ∀ i j : C, i ≠ j →
    (if s ≠ 0 ∧ t ≠ 0 ∧ (s ≠ 1 ∨ t ≠ 1) then good (parallel (moves s i j) (moves t i j))
    else covers (parallel (moves s i j) (moves t i j)) (moves (join s t) i j)) = true := by
  decide +kernel

private theorem branch_rule (s t : S) {i j : C} (ne : i ≠ j) :
    Models (branch s t i j) (moves (reduce s t) i j) := by
  have h := branch_check s t i j ne
  split at h
  · exact of_good h
  · exact of_covers h

private theorem parallel_rule (s t : S) {i j : C} (ne : i ≠ j) :
    Models (parallel (moves s i j) (moves t i j)) (moves (join s t) i j) := by
  have h := parallel_check s t i j ne
  split at h
  · exact of_good h
  · exact of_covers h

set_option maxHeartbeats 1000000 in
private theorem swap_check : ∀ s : S, ∀ i j : C, i ≠ j →
    ((moves s i j).all fun p => (moves s j i).contains (p.2, p.1)) = true := by
  decide +kernel

private theorem swap {s : S} {i j : C} {a b : R} (ne : i ≠ j)
    (h : (a,b) ∈ moves s i j) : (b,a) ∈ moves s j i :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (swap_check s i j ne) (a,b) h)

theorem transition (d s t : S) {i j : C} (ne : i ≠ j) (u v : R)
    (w : P) (hw : w ∈ moves (join d (reduce s t)) i j)
    (hu : u ^^^ w.1 ≠ 0) (hv : v ^^^ w.2 ≠ 0) :
    ∃ (k : C) (r p q : P), k ≠ i ∧ k ≠ j ∧ r ∈ moves d i j ∧
      p ∈ moves s i k ∧ q ∈ moves t k j ∧
      unit i ^^^ unit j ^^^ p.2 ^^^ q.1 ≠ 0 ∧
      (u ^^^ r.1) ^^^ (unit k ^^^ p.1) ≠ 0 ∧
      (v ^^^ r.2) ^^^ (unit k ^^^ q.2) ≠ 0 := by
  obtain ⟨z, hz, h₁, h₂⟩ := parallel_rule d (reduce s t) ne w hw u v hu hv
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  change u ^^^ (r.1 ^^^ e.1) ≠ 0 at h₁
  change v ^^^ (r.2 ^^^ e.2) ≠ 0 at h₂
  rw [← BitVec.xor_assoc] at h₁ h₂
  obtain ⟨b, hb, h₃, h₄⟩ := branch_rule s t ne e he _ _ h₁ h₂
  obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨p, hp, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  simp only [other, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hk
  simp only [List.mem_filter, bne_iff_ne] at hq
  exact ⟨k, r, p, q, hk.2.1, hk.2.2, hr, hp, hq.1, hq.2, h₃, h₄⟩

abbrev Decors := Nat → Nat → S
abbrev Extras := Nat → Nat → R

def total (l : List Nat) (f : Nat → R) : R :=
  l.foldr (fun y acc => f y ^^^ acc) 0

def term (G : Graph) (c : Coloring 4) (F : Extras) (x y : Nat) : R :=
  if G.edge x y then unit (c y) ^^^ F x y else 0

def row (G : Graph) (c : Coloring 4) (F : Extras) (x : Nat) : R :=
  total G.verts (term G c F x)

def Solves (G : Graph) (d : Decors) (c : Coloring 4) (F : Extras) : Prop :=
  Proper G c ∧ (∀ x y, G.Adj x y → (F x y, F y x) ∈ moves (d x y) (c x) (c y)) ∧
  ∀ x ∈ G.verts, row G c F x ≠ 0

def Ready (G : Graph) : Prop :=
  ∀ d : Decors, (∀ x y, d x y = d y x) → ∃ c F, Solves G d c F

private theorem total_congr {l : List Nat} {f g : Nat → R}
    (h : ∀ x ∈ l, f x = g x) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x ^^^ total l f = g x ^^^ total l g
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem total_perm {l m : List Nat} (p : l.Perm m) (f : Nat → R) :
    total l f = total m f := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun a => f x ^^^ a) ih
  | swap x y l =>
    change f y ^^^ (f x ^^^ total l f) = f x ^^^ (f y ^^^ total l f)
    ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_zero {l : List Nat} {f : Nat → R} (h : ∀ z ∈ l, f z = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x ^^^ total l f = 0
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]
    rfl

variable {G : Graph} {v x y : Nat} {c : Coloring 4} {F H : Extras}

private theorem row_replace (simple : Simple G) (edge : G.Adj x y)
    (same : ∀ z ∈ G.verts, z ≠ y → H x z = F x z) :
    row G c H x = (row G c F x ^^^ F x y) ^^^ H x y := by
  have perm := List.perm_cons_erase (simple.ends edge).2.1
  have tail : total (G.verts.erase y) (term G c H x) =
      total (G.verts.erase y) (term G c F x) := by
    apply total_congr
    intro z hz
    obtain ⟨ne, mem⟩ := simple.nodup.mem_erase_iff.mp hz
    simp [term, same z mem ne]
  unfold row
  rw [total_perm perm, total_perm perm (term G c F x)]
  change term G c H x y ^^^ total _ _ = (term G c F x y ^^^ total _ _ ^^^ F x y) ^^^ H x y
  rw [tail]
  change G.edge x y = true at edge
  simp only [term, edge, if_true]
  generalize total _ _ = a
  calc
    _ = (unit (c y) ^^^ a) ^^^ H x y := by ac_rfl
    _ = _ := by
      have e : (unit (c y) ^^^ F x y ^^^ a) ^^^ F x y =
          (unit (c y) ^^^ a) ^^^ (F x y ^^^ F x y) := by ac_rfl
      rw [e, BitVec.xor_self, BitVec.xor_zero]

private theorem row_old (simple : Simple G) (fresh : v ∉ G.verts)
    {a b : Nat} {z : Nat} (hz : z ∈ G.verts) {c' : Coloring 4}
    (same : ∀ u ∈ G.verts, c' u = c u) (eq : ∀ u ∈ G.verts, H z u = F z u) :
    row (attach G v [a,b]) c' H z =
      row G c F z ^^^ (if z = a ∨ z = b then unit (c' v) ^^^ H z v else 0) := by
  have ne : z ≠ v := fun e => fresh (e ▸ hz)
  have none : G.edge z v ≠ true := fun h => fresh (simple.ends h).2.1
  change term (attach G v [a,b]) c' H z v ^^^ total G.verts _ = _
  rw [BitVec.xor_comm]
  congr 1
  · apply total_congr
    intro u hu
    have uv : u ≠ v := fun e => fresh (e ▸ hu)
    simp [term, attach, ne, uv, same u hu, eq u hu]
  · simp [term, attach, ne, none]

private theorem row_new (simple : Simple G) (fresh : v ∉ G.verts)
    (edge : G.Adj x y) (c : Coloring 4) (H : Extras) :
    row (attach G v [x,y]) c H v =
      unit (c x) ^^^ unit (c y) ^^^ H v x ^^^ H v y := by
  obtain ⟨hx, hy, ne⟩ := simple.ends edge
  have vx : v ≠ x := fun e => fresh (e.symm ▸ hx)
  have vy : v ≠ y := fun e => fresh (e.symm ▸ hy)
  have none : ∀ z, G.edge v z ≠ true := fun _ h => fresh (simple.ends h).1
  let f := term (attach G v [x,y]) c H v
  have hv : f v = 0 := by simp [f, term, attach, none, vx, vy]
  have hu : f x = unit (c x) ^^^ H v x := by simp [f, term, attach]
  have hw : f y = unit (c y) ^^^ H v y := by simp [f, term, attach]
  have py := List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hy)
  have tz : total ((G.verts.erase x).erase y) f = 0 := by
    apply total_zero
    intro z hz
    obtain ⟨zy, hz⟩ := (simple.nodup.erase x).mem_erase_iff.mp hz
    obtain ⟨zx, _⟩ := simple.nodup.mem_erase_iff.mp hz
    simp [f, term, attach, none, zx, zy, vx, vy]
  change f v ^^^ total G.verts f = _
  rw [hv, total_perm (List.perm_cons_erase hx)]
  change 0 ^^^ (f x ^^^ total (G.verts.erase x) f) = _
  rw [total_perm py]
  change 0 ^^^ (f x ^^^ (f y ^^^ total _ f)) = _
  rw [tz, hu, hw]
  simp only [show (0 : R) = 0#4 from rfl, BitVec.xor_zero, BitVec.zero_xor]
  ac_rfl

/-- Eliminate the last vertex against its two older neighbours. -/
theorem ready_step (simple : Simple G) (ih : Ready G) (fresh : v ∉ G.verts)
    (edge : G.Adj x y) : Ready (attach G v [x,y]) := by
  intro d sym
  obtain ⟨hx, hy, ne⟩ := simple.ends edge
  have old : ∀ u ∈ G.verts, u ≠ v := fun _ h e => fresh (e ▸ h)
  have xv := old x hx
  have yv := old y hy
  let h := join (d x y) (reduce (d x v) (d v y))
  let d' : Decors := fun a b =>
    if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then h else d a b
  have ds : ∀ a b, d' a b = d' b a := by
    intro a b
    simp only [d']
    rw [sym a b]
    have same : ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ↔
        ((b = x ∧ a = y) ∨ (b = y ∧ a = x)) := by grind
    simp only [same]
  obtain ⟨c, F, pc, allowed, goodRows⟩ := ih d' ds
  let u := row G c F x ^^^ F x y
  let w := row G c F y ^^^ F y x
  have mem : (F x y, F y x) ∈ moves h (c x) (c y) := by
    simpa [d'] using allowed x y edge
  have ux : u ^^^ F x y ≠ 0 := by simpa [u, BitVec.xor_assoc] using goodRows x hx
  have wy : w ^^^ F y x ≠ 0 := by simpa [w, BitVec.xor_assoc] using goodRows y hy
  obtain ⟨k, r, p, q, ki, kj, hr, hp, hq, hnew, hleft, hright⟩ :=
    transition (d x y) (d x v) (d v y) (pc edge) u w (F x y, F y x) mem ux wy
  let c' : Coloring 4 := fun z => if z = v then k else c z
  let L : Extras := fun a b =>
    if a = x ∧ b = y then r.1 else if a = y ∧ b = x then r.2 else F a b
  let H : Extras := fun a b =>
    if a = v then (if b = x then p.2 else q.1)
    else if b = v then (if a = x then p.1 else q.2)
    else L a b
  have cold : ∀ z ∈ G.verts, c' z = c z := fun z hz => if_neg (old z hz)
  have hold : ∀ z ∈ G.verts, ∀ b ∈ G.verts, H z b = L z b := by
    intro z hz b hb
    simp [H, old z hz, old b hb]
  have proper : Proper (attach G v [x,y]) c' := by
    intro a b e
    rcases attach_adj.mp e with e | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
    · obtain ⟨ha, hb, _⟩ := simple.ends e
      rw [cold a ha, cold b hb]
      exact pc e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl
      · simpa [c', xv] using ki
      · simpa [c', yv] using kj
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hadj
      rcases hadj with rfl | rfl
      · simpa [c', xv] using ki.symm
      · simpa [c', yv] using kj.symm
  refine ⟨c', H, proper, ?_, ?_⟩
  · intro a b e
    rcases attach_adj.mp e with e | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · obtain ⟨ha, hb, _⟩ := simple.ends e
      rw [hold a ha b hb, hold b hb a ha, cold a ha, cold b hb]
      by_cases f : a = x ∧ b = y
      · obtain ⟨rfl, rfl⟩ := f
        simpa [L, ne, ne.symm] using hr
      by_cases g : a = y ∧ b = x
      · obtain ⟨rfl, rfl⟩ := g
        rw [sym]
        simpa [L, ne, ne.symm] using swap (pc edge) hr
      have f' : ¬(b = y ∧ a = x) := fun h => f h.symm
      have g' : ¬(b = x ∧ a = y) := fun h => g h.symm
      simpa [d', L, f, g, f', g'] using allowed a b e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · rw [sym]
        simpa [H, c', xv] using swap ki.symm hp
      · simpa [H, c', yv, ne.symm] using hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simpa [H, c', xv] using hp
      · rw [sym]
        simpa [H, c', yv, ne.symm] using swap kj hq
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [row_new simple fresh edge]
      simpa [H, c', xv, yv, ne.symm] using hnew
    rw [row_old simple fresh hz cold (hold z hz)]
    by_cases zx : z = x
    · subst z
      have eq : ∀ b ∈ G.verts, b ≠ y → L x b = F x b := by
        intro b _ by'
        simp [L, ne, by']
      rw [row_replace simple edge eq]
      simpa [L, H, c', xv, u] using hleft
    by_cases zy : z = y
    · subst z
      have eq : ∀ b ∈ G.verts, b ≠ x → L y b = F y b := by
        intro b _ bx
        simp [L, ne.symm, bx]
      rw [row_replace simple (simple.symm edge) eq]
      simpa [L, H, c', yv, ne.symm, w] using hright
    have eq : row G c L z = row G c F z := by
      apply total_congr
      intro b _
      simp [term, L, zx, zy]
    simpa [eq, zx, zy] using goodRows z hz

private theorem start_check : ∀ s : S, ((moves s 0 1).any fun r =>
    (unit 1 ^^^ r.1 != 0) && (unit 0 ^^^ r.2 != 0)) = true := by decide +kernel

private theorem ready_edge (ne : x ≠ y) : Ready (complete [x,y]) := by
  intro d sym
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp (start_check (d x y))
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  let c : Coloring 4 := fun z => if z = x then 0 else 1
  let F : Extras := fun a _ => if a = x then r.1 else r.2
  have ends : ∀ a b, (complete [x,y]).Adj a b → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
    intro a b e
    simp at e
    grind
  refine ⟨c, F, ?_, ?_, ?_⟩
  · intro a b e
    rcases ends a b e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [c, ne.symm]
  · intro a b e
    rcases ends a b e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [F, c, ne.symm] using hr
    · rw [sym]
      simpa [F, c, ne.symm] using swap (by decide : (0 : C) ≠ 1) hr
  · intro z hz
    change z ∈ [x,y] at hz
    simp at hz
    rcases hz with rfl | rfl
    · simpa [row, total, term, complete, ne, ne.symm, c, F,
        show (0 : R) = 0#4 from rfl] using h.1
    · simpa [row, total, term, complete, ne, ne.symm, c, F,
        show (0 : R) = 0#4 from rfl] using h.2

private theorem len_two {s : List Nat} (h : s.length = 2) : ∃ a b, s = [a,b] := by
  cases s with
  | nil => contradiction
  | cons a l =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h)
    exact ⟨a, b, rfl⟩

private theorem triangle (fresh : v ∉ [x,y]) :
    complete [v,x,y] = attach (complete [x,y]) v [x,y] := by
  have eq : (complete [v,x,y]).edge = (attach (complete [x,y]) v [x,y]).edge := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    change (complete [v,x,y]).Adj a b ↔ (attach (complete [x,y]) v [x,y]).Adj a b
    simp at fresh ⊢
    grind
  exact congrArg (Graph.mk [v,x,y]) eq

theorem ready (t : KTree 2 G) : Ready G := by
  induction t with
  | @base s nd size =>
    cases s with
    | nil => contradiction
    | cons v l =>
      obtain ⟨x, y, rfl⟩ := len_two (Nat.succ.inj size)
      obtain ⟨fresh, pairs⟩ := List.nodup_cons.mp nd
      have ne : x ≠ y := by simpa using pairs
      have small := KTree.base (k := 1) pairs rfl
      rw [triangle fresh]
      exact ready_step small.simple (ready_edge ne) fresh (complete_adj.mpr ⟨by simp, by simp, ne⟩)
  | @step G v s prev fresh face size ih =>
    obtain ⟨x, y, rfl⟩ := len_two size
    have ne : x ≠ y := by simpa using face.nodup
    exact ready_step prev.simple ih fresh (face.pair (by simp) (by simp) ne)

private theorem unit_bit : ∀ i j : C, (unit i).getLsbD j.val = (i == j) := by decide +kernel

private theorem plain_bit (l : List Nat) (G : Graph) (c : Coloring 4) (x : Nat) (i : C) :
    (total l (term G c (fun _ _ => 0) x)).getLsbD i.val = true ↔
    (l.countP fun y => G.edge x y && (c y == i)) % 2 = 1 := by
  induction l with
  | nil => simp [total, show (0 : R) = 0#4 from rfl]
  | cons y l ih =>
    change (term G c (fun _ _ => 0) x y ^^^ total l _).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_xor, List.countP_cons]
    have bit : (term G c (fun _ _ => 0) x y).getLsbD i.val =
        (G.edge x y && (c y == i)) := by
      cases e : G.edge x y
      · simp [term, e, show (0 : R) = 0#4 from rfl]
      · simpa [term, e, show (0 : R) = 0#4 from rfl] using unit_bit (c y) i
    rw [bit]
    cases e : G.edge x y && (c y == i)
    · simpa using ih
    · simp only [Bool.true_xor, Bool.not_eq_true', if_true]
      rw [← Bool.not_eq_true, ih]
      omega

theorem plain_odd (sol : Solves G (fun _ _ => 0) c F) : ProperOdd G c := by
  refine ⟨sol.1, ?_⟩
  intro x hx
  have eq : row G c F x = row G c (fun _ _ => 0) x := by
    apply total_congr
    intro y _
    by_cases adj : G.edge x y = true
    · have e : (F x y, F y x) ∈ [(0,0)] := sol.2.1 x y adj
      simp at e
      simp [term, e.1]
    · simp [term, adj]
  apply Classical.byContradiction
  intro bad
  apply sol.2.2 x hx
  rw [eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (total G.verts _).getLsbD i = (0#4).getLsbD i
  rw [BitVec.getLsbD_zero, ← Bool.not_eq_true]
  exact fun h => bad ⟨⟨i,hi⟩, (plain_bit G.verts G c x ⟨i,hi⟩).mp h⟩

end KTreeGraph.Two

namespace KTreeGraph

/-- Odd four-colourability of every finite 2-tree. -/
theorem KTree.odd_four {G : Graph} (t : KTree 2 G) : OddColorable G 4 := by
  obtain ⟨c, _, sol⟩ := Two.ready t (fun _ _ => 0) (fun _ _ => rfl)
  exact ⟨c, Two.plain_odd sol⟩

end KTreeGraph
