import Incidence
import FullBag

namespace KTreeGraph
open Incidence Composition FullBag Separator Blockers

/-- A perfect elimination order read from its clique end. -/
structure BirthOrder (G : Graph) (M : List Nat) (d : Nat → Nat) : Prop where
  root : ∀ u ∈ G.verts, u ∉ M → ∀ v ∈ M, d v < d u
  strict : ∀ ⦃u v⦄, G.Adj u v → d u ≠ d v
  earlier : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w →
    d v < d u → d w < d u → v ≠ w → G.Adj v w

variable {k q n : Nat} {G : Graph} {M T : List Nat} {d : Nat → Nat}

private theorem upper_labels (L : List Nat) (f : Nat → Nat) :
    ∃ b, ∀ x ∈ L, f x < b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨b+f a+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · omega
    have := h _ m
    omega

private theorem front_clique (sg : Simple G) (cl : Clique G T) (sub : M ⊆ T)
    (h : ∀ ⦃u v⦄, G.Adj u v → d u ≠ d v)
    (o : ∀ ⦃u v w⦄, u ∉ T → G.Adj u v → G.Adj u w →
      d v < d u → d w < d u → v ≠ w → G.Adj v w)
    (first : ∀ u ∈ G.verts, u ∉ T → ∀ v ∈ T, d v < d u) :
    ∃ e, BirthOrder G M e := by
  obtain ⟨b,limit⟩ := upper_labels G.verts d
  let e := fun u => if u ∈ M then d u else b+d u
  have sep (u) (_hu : u ∈ G.verts) (nu : u ∉ M) (v) (hv : v ∈ M) : e v < e u := by
    have := limit v (cl.subset (sub hv))
    simp only [e,if_pos hv,if_neg nu]; omega
  refine ⟨e,fun u _ => sep u (by assumption),?_,?_⟩
  · intro u v a
    obtain ⟨m,l,_⟩ := sg.ends a
    have := h a
    have := limit u m
    have := limit v l
    unfold e
    split <;> split <;> omega
  · intro u v w uv uw lv lw ne
    have f (v) (a : G.Adj u v) (l : e v < e u) : v ∈ T ∨ d v < d u := by
      by_cases vm : v ∈ M
      · exact .inl (sub vm)
      right
      by_cases um : u ∈ M
      · exact (Nat.lt_asymm (sep v (sg.ends a).2.1 vm u um) l).elim
      simpa [e,vm,um] using l
    have mu := (sg.ends uv).1
    by_cases ut : u ∈ T
    · have earlierIn (t) (a : G.Adj u t) (l : e t < e u) : t ∈ T := by
        by_cases m : t ∈ T
        · exact m
        exact (Nat.lt_asymm (first t (sg.ends a).2.1 m u ut) ((f t a l).resolve_left m)).elim
      exact cl.pair (earlierIn v uv lv) (earlierIn w uw lw) ne
    exact o ut uv uw ((f v uv lv).elim (first u mu ut v) id)
      ((f w uw lw).elim (first u mu ut w) id) ne

theorem KTree.birth_order (t : KTree k G) (m : Clique G M) :
    ∃ d, BirthOrder G M d := by
  induction t generalizing M with
  | @base s nd sz =>
    have all : Clique (complete s) s :=
      ⟨nd,fun _ a => a,fun _ _ a b z => complete_adj.mpr ⟨a,b,z⟩⟩
    exact front_clique (d := id) (KTree.base nd sz).simple all m.subset
      (fun _ _ e => (complete_adj.mp e).2.2)
      (fun _ _ _ miss e => (miss (complete_adj.mp e).1).elim)
      (fun _ a b => (b a).elim)
  | @step F x s prev fresh face size ih =>
    have sg := (prev.step fresh face size).simple
    rcases clique_split prev fresh face m with old | ⟨_,sub⟩
    · obtain ⟨d,o⟩ := ih old
      obtain ⟨b,lim⟩ := upper_labels F.verts d
      let e := fun z => if z = x then b else d z
      have orig (z) (hz : z ∈ F.verts) : e z = d z :=
        if_neg fun (he : z = x) => fresh (he ▸ hz)
      have low (z) (hz : z ∈ F.verts) : e z < e x := by simpa [orig z hz,show e x = b by simp [e]] using lim z hz
      have back (u v) (a : (attach F x s).Adj u v) (ne : u ≠ x) (l : e v < e u) :
          F.Adj u v := by
        rcases attach_adj.mp a with h | h | ⟨rfl,hu⟩
        · exact h
        · exact (ne h.1).elim
        exact (Nat.lt_asymm (low u (face.subset hu)) l).elim
      refine ⟨e,?_,?_,?_⟩
      · intro u hu nu v hv
        rcases List.mem_cons.mp hu with rfl | h
        · exact low v (old.subset hv)
        rw [orig u h,orig v (old.subset hv)]
        exact o.root u h nu v hv
      · intro u v a
        rcases attach_adj.mp a with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
        · rw [orig u (prev.simple.ends h).1,orig v (prev.simple.ends h).2.1]
          exact o.strict h
        · exact Ne.symm (Nat.ne_of_lt (low v (face.subset h)))
        · exact Nat.ne_of_lt (low u (face.subset h))
      · intro u v w a b l r nvw
        apply attach_adj.mpr
        left
        by_cases ux : u = x
        · subst u
          exact face.pair ((prev.new_neighbors fresh face _).mp a)
            ((prev.new_neighbors fresh face _).mp b) nvw
        have uv := back u v a ux l
        have uw := back u w b ux r
        rw [orig u (prev.simple.ends uv).1,orig v (prev.simple.ends uv).2.1] at l
        rw [orig u (prev.simple.ends uw).1,orig w (prev.simple.ends uw).2.1] at r
        exact o.earlier uv uw l r nvw
    obtain ⟨d,o⟩ := ih face
    let e := fun z => if z = x then 0 else d z + 1
    have orig (z) (hz : z ∈ F.verts) : e z = d z + 1 :=
      if_neg fun (he : z = x) => fresh (he ▸ hz)
    refine front_clique (d := e) sg (new_bag fresh face) sub ?_ ?_ ?_
    · intro u v a
      rcases attach_adj.mp a with h | ⟨rfl,h⟩ | ⟨rfl,h⟩
      · rw [orig u (prev.simple.ends h).1,orig v (prev.simple.ends h).2.1]
        exact fun eq => o.strict h (Nat.succ.inj eq)
      · rw [orig v (face.subset h)]
        simp [e]
      · rw [orig u (face.subset h)]
        simp [e]
    · intro u v w miss a b l r ne
      have back (z) (edge : (attach F x s).Adj u z) : F.Adj u z := by
        rcases attach_adj.mp edge with h | h | h
        · exact h
        · exact (miss (List.mem_cons.mpr (.inl h.1))).elim
        · exact (miss (.tail _ h.2)).elim
      have uv := back v a
      have uw := back w b
      rw [orig u (prev.simple.ends uv).1,orig v (prev.simple.ends uv).2.1] at l
      rw [orig u (prev.simple.ends uw).1,orig w (prev.simple.ends uw).2.1] at r
      exact attach_adj.mpr (.inl (o.earlier uv uw (Nat.lt_of_succ_lt_succ l)
        (Nat.lt_of_succ_lt_succ r) ne))
    · intro u hu nu v hv
      have mem := (List.mem_cons.mp hu).resolve_left fun a => nu (List.mem_cons.mpr (.inl a))
      rw [orig u mem]
      rcases List.mem_cons.mp hv with rfl | h
      · simp [e]
      rw [orig v (face.subset h)]
      exact Nat.succ_lt_succ (o.root u mem (fun a => nu (.tail x a)) v h)

end KTreeGraph
