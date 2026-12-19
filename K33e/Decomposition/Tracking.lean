import K33e.Graph.Connectivity

/-!
# Tracking real and virtual edges in the original block

An edge of a torso is marked if it was introduced as a boundary in some
split. Its private connected set meets both endpoints. Distinct unordered
edges have disjoint private sets. When a boundary coincides with an old
edge, we use the newly omitted side as its witness.
-/

namespace K33e
variable {U V : Type}

def SamePair {A : Type} (x y a b : A) :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def marks (M : Graph U) (a b : U) (L : U → Prop) : Graph (Subtype L) :=
  fun i j => SamePair i.val j.val a b ∨ M i.val j.val

structure Tracked (G : Graph V) (H M : Graph U) (f : U → V)
    (D : U → U → V → Prop) : Prop where
  inj : ∀ ⦃i j⦄, f i = f j → i = j
  symm : Undirected M
  sub : ∀ ⦃i j⦄, M i j → H i j
  direct : ∀ ⦃i j⦄, H i j → ¬ M i j → G (f i) (f j)
  ear : ∀ ⦃i j⦄, M i j → Ear G (f i) (f j) (D i j)
  privateSet : ∀ ⦃i j t⦄, M i j → ¬ D i j (f t)
  apart : ∀ ⦃i j p q z⦄, M i j → M p q → D i j z → D p q z → SamePair i j p q

namespace Tracked

variable {G : Graph V} {H M : Graph U} {f : U → V} {D : U → U → V → Prop}
    {L : U → Prop} {a b : U}

theorem start (G : Graph V) : Tracked G G (fun _ _ => False) id (fun _ _ _ => False) :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h.elim,fun _ _ e _ => e,
    fun _ _ h => h.elim,fun _ _ _ h => h.elim,fun _ _ _ _ _ h => h.elim⟩

def omitted (M : Graph U) (f : U → V) (D : U → U → V → Prop) (L : U → Prop) (z : V) :=
  (∃ i, ¬L i ∧ f i = z) ∨ ∃ i j, M i j ∧ (¬L i ∨ ¬L j) ∧ D i j z

variable (r : Tracked G H M f D)
include r

theorem outside (i : U) (hi : L i) : ¬omitted M f D L (f i) := by
  rintro (⟨j,hj,e⟩|⟨_,_,m,_,h⟩)
  · exact hj ((r.inj e).symm ▸ hi)
  · exact r.privateSet m h

theorem avoids {i j : U} (m : M i j) (hi : L i) (hj : L j) {z : V}
    (d : D i j z) : ¬omitted M f D L z := by
  rintro (⟨t,_,rfl⟩|⟨p,q,n,w,e⟩)
  · exact r.privateSet m d
  · have := r.apart m n d e
    unfold SamePair at this
    grind

/-- Follow one edge into the omitted side, keeping its expansion there. -/
theorem enter {i j : U} (e : H i j) (out : ¬L j) :
    ∃ z, Walk G (omitted M f D L) (f j) z ∧ G (f i) z := by
  have keep : omitted M f D L (f j) := .inl ⟨j,out,rfl⟩
  by_cases m : M i j
  · have p := r.ear m
    obtain ⟨x,dx,hx⟩ := p.left
    obtain ⟨y,dy,hy⟩ := p.right
    have take : ∀ t, D i j t → omitted M f D L t :=
      fun t h => .inr ⟨i,j,m,.inr out,h⟩
    exact ⟨x,.join (.hop keep (take _ dy) hy) ((p.connected dy dx).weaken take),hx⟩
  · exact ⟨f j,.stay keep,r.direct e m⟩

theorem follow (sym : Undirected G) {i j : U} (w : Walk H (fun z => ¬ L z) i j) :
    Walk G (omitted M f D L) (f i) (f j) := by
  apply w.project f (fun x nx => .inl ⟨x,nx,rfl⟩)
  intro x y nx ny e
  obtain ⟨z,wz,e'⟩ := r.enter e ny
  exact .join (.hop (.inl ⟨x,nx,rfl⟩) wz.ends.2 e') (wz.reverse sym)

theorem boundaryEar (s : Side H a b L) (sym : Undirected G) (hs : Undirected H)
    (bi : TwoConnected H) (ne : a ≠ b) {x : U} (nx : ¬L x) :
    Ear G (f a) (f b) (Walk G (omitted M f D L) (f x)) := by
  have p := s.externalEar hs bi ne nx
  have touch : ∀ i, (∃ y, Walk H (fun z => ¬ L z) x y ∧ H i y) →
      ∃ z, Walk G (omitted M f D L) (f x) z ∧ G (f i) z := by
    rintro i ⟨y,w,e⟩
    obtain ⟨z,wz,g⟩ := r.enter e w.ends.2
    exact ⟨z,.join (r.follow sym w) wz,g⟩
  exact ⟨component_linked sym _ _,touch _ p.left,touch _ p.right⟩

theorem descend (s : Side H a b L) (sym : Undirected G) (hs : Undirected H)
    (bi : TwoConnected H) (ne : a ≠ b) :
    ∃ D', Tracked G (torso H a b L) (marks M a b L) (fun i => f i.val) D' := by
  classical
  obtain ⟨x,nx⟩ := s.outside
  let B := Walk G (omitted M f D L) (f x)
  let P := fun i j : Subtype L => SamePair i.val j.val a b
  let W := fun i j : Subtype L => if P i j then B else D i.val j.val
  refine ⟨W,fun _ _ e => Subtype.ext (r.inj e),?_,?_,?_,?_,?_,?_⟩
  · intro i j p
    rcases p with p|m
    · left; unfold SamePair at *; grind
    · exact .inr (r.symm m)
  · intro i j m
    rcases m with p|m
    · right; unfold SamePair at p; grind
    · exact .inl (r.sub m)
  · intro i j e n
    rcases e with e|e
    · exact r.direct e (fun m => n (.inr m))
    · apply False.elim
      apply n
      left
      unfold SamePair
      grind
  · intro i j m
    by_cases p : P i j
    · have h : Ear G (f a) (f b) B := r.boundaryEar s sym hs bi ne nx
      simp only [W,if_pos p]
      rcases p with ⟨u,v⟩|⟨u,v⟩
      · rw [u,v]; exact h
      · rw [u,v]; exact ⟨h.connected,h.right,h.left⟩
    · simp only [W,if_neg p]
      exact r.ear (m.resolve_left p)
  · intro i j t m h
    unfold W at h
    split at h
    · exact r.outside _ t.property h.ends.2
    · next p => exact r.privateSet (m.resolve_left p) h
  · intro i j p q z m n u v
    unfold W at u v
    split at u <;> split at v
    · rename_i h k
      unfold P SamePair at h k
      simp only [SamePair,Subtype.ext_iff]
      grind
    · next _ k => exact False.elim (r.avoids (n.resolve_left k) p.property q.property v u.ends.2)
    · next h _ => exact False.elim (r.avoids (m.resolve_left h) i.property j.property u v.ends.2)
    · next h k =>
        simpa only [SamePair,Subtype.ext_iff] using
          r.apart (m.resolve_left h) (n.resolve_left k) u v

end Tracked
end K33e
