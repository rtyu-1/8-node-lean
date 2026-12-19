import K33e.Protocol.Interface

/-! Exact finite layer sums. No discretization of the entropy values. -/
namespace K33e.Layers
open Lean.Grind Std Protocol

variable {R X : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedRing R]

def total (xs : List X) (f : X → R) := (xs.map f).sum

theorem mono (xs : List X) (f g : X → R) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    have h₀ := h x (by simp)
    have h₁ := ih (fun y hy => h y (by simp [hy]))
    simp [total] at h₁ ⊢
    grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem eq (xs : List X) (f g : X → R) (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left h)

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem scale (xs : List X) (f : X → R) (c : R) :
    total xs (fun x => f x * c) = total xs f * c := by
  induction xs <;> simp [total] at * <;> grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sub (xs : List X) (f g : X → R) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs <;> simp [total] at * <;> grind

structure Grid (a b : R) (I : (R → R) → R) : Prop where
  const : ∀ f c, (∀ h, a < h → h ≤ b → f h = c) → I f = (b-a)*c
  compare : ∀ f g, (∀ h, a < h → h ≤ b → f h ≤ g h) → I f ≤ I g
  plus : ∀ f g, I (fun h => f h + g h) = I f + I g
  times : ∀ k f, I (fun h => k * f h) = k * I f

private theorem combine {a x b : R} {I J : (R → R) → R}
    (g : Grid a x I) (j : Grid x b J) (ax : a < x) (xb : x < b) :
    Grid a b (fun f => I f + J f) := by
  constructor
  · intro f c hf
    rw [g.const f c (fun h ha hx => hf h ha (by grind)),
      j.const f c (fun h hx hb => hf h (by grind) hb)]
    grind
  · intro f q h
    have := g.compare f q fun t ha hx => h t ha (by grind)
    have := j.compare f q fun t hx hb => h t (by grind) hb
    grind
  · intro f q
    rw [g.plus, j.plus]
    grind
  · intro k f
    rw [g.times, j.times]
    grind

noncomputable def step (x h : R) := bit R (h ≤ x)
private noncomputable def rest (x a : R) : R := by
  classical
  exact if a ≤ x then x-a else 0

private theorem grid (xs : List R) (a b : R) (ab : a < b) :
    ∃ I, Grid a b I ∧ ∀ x ∈ xs, I (step x) = rest x a - rest x b := by
  induction xs generalizing a b with
  | nil =>
    refine ⟨fun f => (b-a) * f b, ?_, by simp⟩
    constructor
    · intro f c h
      rw [h b ab (by grind)]
    · intro f q h
      exact OrderedRing.mul_le_mul_of_nonneg_left (h b ab (by grind)) (by grind)
    · intros; grind
    · intros; grind
  | cons x xs ih =>
    by_cases xa : x ≤ a
    · obtain ⟨I,g,e⟩ := ih a b ab
      refine ⟨I,g,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [g.const (step y) 0 (by unfold step bit; intros; split <;> grind)]
        unfold rest
        split <;> grind
      · exact e y hy
    by_cases bx : b ≤ x
    · obtain ⟨I,g,e⟩ := ih a b ab
      refine ⟨I,g,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [g.const (step y) 1 (by unfold step bit; intros; split <;> grind)]
        unfold rest
        split <;> grind
      · exact e y hy
    have ax : a < x := by grind
    have xb : x < b := by grind
    obtain ⟨I,g,e⟩ := ih a x ax
    obtain ⟨J,j,l⟩ := ih x b xb
    refine ⟨_,combine g j ax xb,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [g.const (step y) 1 (by unfold step bit; intros; split <;> grind),
        j.const (step y) 0 (by unfold step bit; intros; split <;> grind)]
      unfold rest
      split <;> grind
    · rw [e y hy,l y hy]
      grind

theorem exact_steps (xs : List R) :
    ∃ b I, Grid 0 b I ∧ ∀ x ∈ xs, 0 ≤ x → I (step x) = x := by
  have upper : ∃ b : R, 0 < b ∧ ∀ x ∈ xs, x ≤ b := by
    induction xs with
    | nil => exact ⟨1, OrderedRing.zero_lt_one, by simp⟩
    | cons x xs ih =>
      obtain ⟨b,hb,h⟩ := ih
      by_cases e : x ≤ b
      · exact ⟨b,hb,by grind⟩
      · exact ⟨x,by grind,by grind⟩
  obtain ⟨b,hb,h⟩ := upper
  obtain ⟨I,g,e⟩ := grid xs 0 b hb
  refine ⟨b,I,g,?_⟩
  intro x hx h₀
  have := h x hx
  rw [e x hx]
  unfold rest
  split <;> grind

omit [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Grid.weighted {b : R} {I : (R → R) → R} (g : Grid 0 b I)
    (xs : List X) (w x : X → R) (e : ∀ a ∈ xs, I (step (x a)) = x a) :
    I (fun h => total xs (fun a => w a * step (x a) h)) = total xs (fun a => w a * x a) := by
  induction xs with
  | nil =>
    simp [total]
    rw [g.const _ 0 (by intros; rfl)]
    grind
  | cons a xs ih =>
    have he := ih fun z hz => e z (by simp [hz])
    simp only [total,List.map_cons,List.sum_cons] at he ⊢
    rw [g.plus, g.times (w a) (step (x a)), e a (by simp), he]

end K33e.Layers
