import K33e.Wheel.WheelRows

/-! Closure of all local tests under nonnegative linear combination.
A single orientation of the marked edges must work in every summand. -/
namespace K33e.Wheel

open K33e.Protection Lean.Grind Std
noncomputable section
open Classical

variable {V R : Type} [CommRing R] {S : V → Prop} {E : V → V → Prop}
  {d d' : V → V → R} {k k' : R} {r r' : Rows R V} {c : R}

def mix (c : R) (r r' : Rows R V) : Rows R V :=
  r.map (fun h => (c * h.1, h.2)) ++ r'

def blend (c : R) (d d' : V → V → R) (x y : V) := c * d x y + d' x y

theorem mix_total (c : R) (f g : V → R) (xs : List V) :
    total (fun x => c * f x + g x) xs = c * total f xs + total g xs := by
  induction xs <;> simp only [total] <;> grind only

theorem mix_mass (c : R) (r r' : Rows R V) (p : (V → Prop) → Prop) :
    mass (mix c r r') p = c * mass r p + mass r' p := by
  unfold mix mass
  rw [total_append, total_map]
  congr 1
  induction r with
  | nil => simp [total, Semiring.mul_zero]
  | cons h r ih =>
    rw [total, total, ih]
    split <;> grind only

theorem mix_lam (c k k' : R) (r r' : Rows R V) :
    lam (c * k + k') (mix c r r') = fun x => c * lam k r x + lam k' r' x := by
  funext x
  unfold lam
  rw [mix_mass]
  grind only

theorem mix_value (c k k' : R) (r r' : Rows R V) (xs : List V) :
    value (c * k + k') (mix c r r') xs = c * value k r xs + value k' r' xs := by
  unfold value
  rw [mix_mass, mix_lam, mix_total]
  grind only

theorem mix_base (c k k' : R) (r r' : Rows R V) (xs : List V) (p : (V → Prop) → Prop) :
    base (c * k + k') (mix c r r') xs p = c * base k r xs p + base k' r' xs p := by
  unfold base
  rw [mix_mass, mix_lam, mix_total]
  grind only

theorem mix_fee (c : R) (d d' : V → V → R) (xs : List V) (x y : V) :
    fee (blend c d d') xs x y = c * fee d xs x y + fee d' xs x y := by
  unfold fee blend
  split <;> grind only

theorem mix_tight (c : R) {x y : V} (h : Tight d k r x y) (g : Tight d' k' r' x y) :
    Tight (blend c d d') (c * k + k') (mix c r r') x y := by
  unfold Tight at *
  rw [mix_mass]
  unfold blend
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Aligned (d : V → V → R) (E : V → V → Prop) :=
  ∀ u v s z, E u v → E s z → ¬ (u = s ∧ v = z) →
    d u z + d v s ≤ d u s + d v z

structure Ready (d : V → V → R) (S : V → Prop) (E : V → V → Prop)
    (k : R) (r : Rows R V) : Prop where
  tests : Tests d S E k r
  metric : Metric d
  aligned : Aligned d E

theorem Ready.joint (w : Ready d S E k r) : Joint d S E k r := w.tests.joint w.metric

theorem blend_metric (hc : 0 ≤ c) (m : Metric d) (n : Metric d') :
    Metric (blend c d d') := by
  constructor
  · intro x y
    have := OrderedRing.mul_nonneg hc (m.nonneg x y)
    have := n.nonneg x y
    unfold blend
    grind only
  · intro x
    rw [blend, m.diag, n.diag]
    grind only
  · intro x y
    rw [blend, blend, m.sym x y, n.sym x y]
  · intro x y z
    have := OrderedRing.mul_le_mul_of_nonneg_left (m.tri x y z) hc
    have := n.tri x y z
    unfold blend
    grind only

theorem blend_aligned (hc : 0 ≤ c) (m : Aligned d E) (n : Aligned d' E) :
    Aligned (blend c d d') E := by
  intro u v s z he hf hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (m _ _ _ _ he hf hn) hc
  have := n _ _ _ _ he hf hn
  unfold blend
  grind only

def matching (d : V → V → R) (u v s z : V) :=
  shorter (d u s + d v z) (d u z + d v s)

theorem matching_eq (m : Metric d) (h : Aligned d E) {u v s z : V} (he : E u v) (hf : E s z) :
    matching d u v s z = if u = s ∧ v = z then 0 else d u z + d v s := by
  unfold matching shorter
  by_cases hn : u = s ∧ v = z
  · obtain ⟨rfl,rfl⟩ := hn
    have := m.nonneg u v
    have := m.nonneg v u
    rw [m.diag, m.diag, if_pos (And.intro rfl rfl)]
    split <;> grind only
  · have := h _ _ _ _ he hf hn
    rw [if_neg hn]
    split <;> grind only

theorem blend_matching (hc : 0 ≤ c) (m : Ready d S E k r) (n : Ready d' S E k' r')
    {u v s z : V} (he : E u v) (hf : E s z) :
    matching (blend c d d') u v s z = c * matching d u v s z + matching d' u v s z := by
  rw [matching_eq (blend_metric hc m.metric n.metric) (blend_aligned hc m.aligned n.aligned) he hf,
    matching_eq m.metric m.aligned he hf, matching_eq n.metric n.aligned he hf]
  unfold blend
  split <;> grind only

theorem Ready.combine (hc : 0 ≤ c) (m : Ready d S E k r) (n : Ready d' S E k' r') :
    Ready (blend c d d') S E (c * k + k') (mix c r r') := by
  refine ⟨?_, blend_metric hc m.metric n.metric, blend_aligned hc m.aligned n.aligned⟩
  constructor
  · intro h hh
    rcases List.mem_append.mp hh with hm | hn
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
      exact OrderedRing.mul_nonneg hc (m.tests.weights _ hx)
    · exact n.tests.weights _ hn
  · intro x hx
    rw [mix_lam]
    have := OrderedRing.mul_nonneg hc (m.tests.corrections _ hx)
    have := n.tests.corrections _ hx
    grind only
  · intro x y he
    exact mix_tight c (m.tests.tight _ _ he) (n.tests.tight _ _ he)
  · intro xs nd ok x hx y hy
    rw [mix_value, blend]
    have := OrderedRing.mul_le_mul_of_nonneg_left (m.tests.diameter xs nd ok x hx y hy) hc
    have := n.tests.diameter xs nd ok x hx y hy
    grind only
  · intro xs nd ok u v he h x hx
    rw [mix_base, mix_fee]
    unfold blend
    have := OrderedRing.mul_le_mul_of_nonneg_left (m.tests.single xs nd ok u v he h x hx) hc
    have := n.tests.single xs nd ok u v he h x hx
    grind only
  · intro xs nd ok u v he h s z hf g
    have hb := blend_matching hc m n he hf
    unfold matching at hb
    rw [hb, mix_base, mix_fee, mix_fee]
    unfold blend
    have := OrderedRing.mul_le_mul_of_nonneg_left (m.tests.pair xs nd ok u v he h s z hf g) hc
    have := n.tests.pair xs nd ok u v he h s z hf g
    grind only

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem nil_total (xs : List V) :
    total (lam (0 : R) []) xs = 0 := by
  induction xs <;> simp [lam, mass, total] at * <;> grind only

theorem ready_zero (S : V → Prop) (E : V → V → Prop) :
    Ready (fun _ _ => (0 : R)) S E 0 [] := by
  have h : ∀ xs : List V, value (0 : R) [] xs = 0 := by
    intro xs
    rw [value, nil_total]
    simp [mass, total]
    grind only
  have g : ∀ (xs : List V) p, base (0 : R) [] xs p = 0 := by
    intro xs p
    rw [base, nil_total]
    simp [mass, total]
    grind only
  constructor
  · constructor
    · simp
    · intro x _
      unfold lam mass
      rw [total]
      grind only
    · intro x y _
      unfold Tight mass
      rw [total]
      grind only
    · intro xs _ _ x _ y _
      rw [h]
      grind only
    · intro xs _ _ u v _ _ x _
      rw [g, fee]
      grind only
    · intro xs _ _ u v _ _ s z _ _
      rw [g, fee, fee, shorter]
      grind only
  · constructor <;> intros <;> grind only
  · intro u v s z _ _ _
    grind only

attribute [local instance] Semiring.natCast

def encode (φ : V → Nat) (e : V × V) := (φ e.1, φ e.2)

private theorem pairwise_any {A : Type} {l : List A} {P : A → A → Prop}
    (h : l.Pairwise P) (x y : A) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    P x y ∨ P y x := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz, ht⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Or.inl (hz y ((List.mem_cons.mp hy).resolve_left (Ne.symm ne)))
    rcases List.mem_cons.mp hy with rfl | hy1
    · exact Or.inr (hz x hx1)
    exact ih ht hx1 hy1

/-- The cyclic words checked in Basic.lean may start at different rim
positions. Only a common orientation of each edge is used here. -/
theorem aligned_of_order {a : Atom} {φ : V → Nat} (w : Layout a φ S E)
    (es : List (V × V)) (cover : ∀ x y, E x y → (x,y) ∈ es)
    (hp : (es.map (encode φ)).Pairwise fun e f => crossed a e f ≤ straight a e f) :
    Aligned (distance R a φ) E := by
  intro u v s z he hf ne
  have h := pairwise_any (List.pairwise_map.mp hp) (u,v) (s,z) (cover u v he) (cover s z hf)
    (by intro e; exact ne (Prod.mk.inj e))
  have m := row_metric (R := R) w
  have cv {x y p q : V} (h₀ : crossed a (encode φ (x,y)) (encode φ (p,q)) ≤
      straight a (encode φ (x,y)) (encode φ (p,q))) :
      distance R a φ x q + distance R a φ y p ≤ distance R a φ x p + distance R a φ y q := by
    unfold distance
    rw [← Semiring.natCast_add, ← Semiring.natCast_add]
    exact OrderedRing.natCast_le_natCast_of_le _ _ h₀
  rcases h with h | h
  · exact cv h
  · have h' := cv (x := s) (y := z) (p := u) (q := v) h
    rw [m.sym s v, m.sym z u, m.sym s u, m.sym z v] at h'
    grind only

structure Term (V R : Type) where
  cost : R
  kind : Atom
  label : V → Nat

def Admissible (S : V → Prop) (E : V → V → Prop) (t : Term V R) :=
  0 ≤ t.cost ∧ Layout t.kind t.label S E ∧ Aligned (distance R t.kind t.label) E

def sumDist : List (Term V R) → V → V → R
  | [] => fun _ _ => 0
  | t :: ts => blend t.cost (distance R t.kind t.label) (sumDist ts)

def sumK : List (Term V R) → R
  | [] => 0
  | t :: ts => t.cost * Wheel.k t.kind + sumK ts

def sumRows : List (Term V R) → Rows R V
  | [] => []
  | t :: ts => mix t.cost (rows R t.kind t.label) (sumRows ts)

theorem sum_ready {ts : List (Term V R)} (ok : ∀ t ∈ ts, Admissible S E t) :
    Ready (sumDist ts) S E (sumK ts) (sumRows ts) := by
  induction ts with
  | nil => exact ready_zero S E
  | cons t ts ih =>
    obtain ⟨⟨hc,hl,ha⟩,ht⟩ := List.forall_mem_cons.mp ok
    exact Ready.combine hc ⟨row_tests hl, row_metric hl, ha⟩ (ih ht)

/-- One set of weights protects every marked edge for the combined
distance, including probe positions not specified by the decomposition. -/
theorem sum_joint {ts : List (Term V R)} (ok : ∀ t ∈ ts, Admissible S E t)
    (eq : d = sumDist ts) : Joint d S E (sumK ts) (sumRows ts) :=
  eq.symm ▸ (sum_ready ok).joint

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem sum_tight {ts : List (Term V R)} {x y : V}
    (ok : ∀ t ∈ ts, (t.label x, t.label y) ∈ rim t.kind ++ spoke t.kind) :
    Tight (sumDist ts) (sumK ts) (sumRows ts) x y := by
  induction ts with
  | nil =>
    simp only [Tight, sumDist, sumK, sumRows, mass, total]
    grind only
  | cons t ts ih =>
    obtain ⟨ht,hr⟩ := List.forall_mem_cons.mp ok
    exact mix_tight t.cost (row_tight ht) (ih hr)

end
end K33e.Wheel
