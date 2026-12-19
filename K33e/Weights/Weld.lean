import K33e.Weights.TorsoJoin
import K33e.Weights.MetricSum

/-! Identify two corresponding pairs of points without identifying other
zero-distance pairs. The resulting two isometric copies have exactly two
common vertices. -/
namespace K33e.Protection
open Lean.Grind Std
noncomputable section
open Classical

variable {R U W V : Type} {a b : U} {c f : W} {d : U → U → R} {e : W → W → R}
  {D : V → V → R} {i : U → V} {j : W → V}

abbrev Space (U : Type) (c f : W) := U ⊕ {z : W // z ≠ c ∧ z ≠ f}

def into (a b : U) (c f y : W) : Space U c f :=
  if h : y = c then .inl a else if k : y = f then .inl b else .inr ⟨y, h, k⟩

def reprPoint (p : Space U c f) : U ⊕ W :=
  match p with | .inl x => .inl x | .inr z => .inr z.val

theorem into_inj (ab : a ≠ b) (c f : W) : ∀ ⦃x y⦄, into a b c f x = into a b c f y → x = y := by
  let back : Space U c f → W
    | .inl z => if z = a then c else f
    | .inr z => z.val
  have inv (y) : back (into a b c f y) = y := by
    unfold into
    split
    · subst y; simp [back]
    split
    · subst y; simp [back, Ne.symm ab]
    rfl
  intro x y h
  exact (inv x).symm.trans ((congrArg back h).trans (inv y))

theorem space_cover (a b : U) (c f : W) :
    ∀ x : Space U c f, allOf Sum.inl x ∨ allOf (into a b c f) x := by
  rintro (x | ⟨y, hy, hy'⟩)
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y, by simp [into, hy, hy']⟩

theorem finite_images (left : Enumerated U) (right : Enumerated W)
    (cover : ∀ x, allOf i x ∨ allOf j x) : Enumerated V := by
  obtain ⟨xs, hx⟩ := left
  obtain ⟨ys, hy⟩ := right
  refine ⟨xs.map i ++ ys.map j, ?_⟩
  intro x
  rw [List.mem_append]
  rcases cover x with ⟨y, rfl⟩|⟨z, rfl⟩
  · exact .inl (List.mem_map_of_mem (hx y))
  · exact .inr (List.mem_map_of_mem (hy z))

variable [CommRing R] [LE R]

structure Weld (d : U → U → R) (e : W → W → R) (D : V → V → R)
    (a b : U) (c f : W) (i : U → V) (j : W → V) : Prop where
  left : Embedding d D i
  right : Embedding e D j
  first : i a = j c
  second : i b = j f
  cover : ∀ x, allOf i x ∨ allOf j x
  common : ∀ x, allOf i x → allOf j x → x = i a ∨ x = i b
  cross : ∀ x y, D (i x) (j y) = shorter (d x a + e c y) (d x b + e f y)

variable [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem zero_equiv (m : Metric D) {x y z t : V} (hx : D x y = 0) (hz : D z t = 0) :
    D x z = D y t := by
  have l₁ := m.tri x z y
  have l₂ := m.tri y z t
  have r₁ := m.tri y t x
  have r₂ := m.tri x t z
  rw [m.sym y x] at r₁
  rw [m.sym t z] at l₂
  grind only

theorem weld (md : Metric d) (me : Metric e) (ab : a ≠ b) (cf : c ≠ f)
    (len : d a b = e c f) :
    ∃ (V : Type) (D : V → V → R) (i : U → V) (j : W → V),
      Metric D ∧ Weld d e D a b c f i j := by
  let B := sumDist d e a b c f
  let D := fun x y : Space U c f => B (reprPoint x) (reprPoint y)
  have m : Metric B := sumMetric md me a b c f len
  have z (y : W) : B (reprPoint (into a b c f y)) (.inr y) = 0 := by
    unfold into
    split
    · subst y; exact sumDist_first md me a b c f
    split
    · subst y; exact sumDist_second md me a b c f
    exact me.diag y
  refine ⟨Space U c f, D, Sum.inl, into a b c f, ?_, ?_⟩
  · exact ⟨fun _ _ => m.nonneg _ _, fun _ => m.diag _, fun _ _ => m.sym _ _,
      fun _ _ _ => m.tri _ _ _⟩
  · refine ⟨⟨fun _ _ e => Sum.inl.inj e, fun _ _ => rfl⟩,
      ⟨into_inj ab c f, fun x y => zero_equiv m (z x) (z y)⟩,
      by simp [into], by simp [into, Ne.symm cf], space_cover _ _ _ _, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      unfold into at h
      split at h
      · exact .inl h.symm
      split at h
      · exact .inr h.symm
      contradiction
    · intro x y
      exact zero_equiv m (m.diag (.inl x)) (z y)

def properImage (i : U → V) (M : Graph U) : Graph V :=
  fun x y => edgesOf i M x y ∧ x ≠ y

def combined (i : U → V) (j : W → V) (G : Graph U) (H : Graph W) : Graph V :=
  fun x y => edgesOf i G x y ∨ edgesOf j H x y

def retained (i : U → V) (j : W → V) (M : Graph U) (N : Graph W) : Graph V :=
  fun x y => properImage i M x y ∨ properImage j N x y

omit [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem proper_inside (i : U → V) (M : Graph U) (x y : V) (p : properImage i M x y) :
    allOf i x ∧ allOf i y ∧ x ≠ y := by
  obtain ⟨⟨z, t, rfl, rfl, _⟩, ne⟩ := p
  exact ⟨⟨z, rfl⟩, ⟨t, rfl⟩, ne⟩

theorem Weld.certified {G M : Graph U} {H N : Graph W} (w : Weld d e D a b c f i j)
    (m : Metric D) (half : Halves R) (left : Certified d G M) (right : Certified e H N)
    (ne : a ≠ b) (em : M a b) (en : N c f) :
    Certified D (combined i j G H) (retained i j M N) := by
  have distinct : i a ≠ i b := fun eq => ne (w.left.inj eq)
  have p : Patch D (allOf i) (allOf j) (properImage i M) (properImage j N) (i a) (i b) :=
    ⟨⟨⟨_,rfl⟩, ⟨_,rfl⟩, ⟨⟨_,_,rfl,rfl,em⟩,distinct⟩, distinct⟩,
     ⟨⟨_,w.first.symm⟩, ⟨_,w.second.symm⟩, ⟨⟨_,_,w.first.symm,w.second.symm,en⟩,distinct⟩,
       distinct⟩, w.common, proper_inside _ _, proper_inside _ _⟩
  exact sew w.left w.right m half left right p w.cover (fun _ _ h => h.1) (fun _ _ h => h.1)

end
end K33e.Protection
