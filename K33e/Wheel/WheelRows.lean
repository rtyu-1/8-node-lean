import K33e.Wheel.Basic
import K33e.Wheel.WheelProbe

/-! Pulling the finite atom tests back to an arbitrary vertex set. -/
namespace K33e.Wheel
open K33e.Protection Lean.Grind Std
noncomputable section
open Classical

variable {V R : Type} {a : Atom} {φ : V → Nat} {S : V → Prop} {E : V → V → Prop}

/-- Labels are not required to be injective on a fibre. Only representatives
with positive correction must label a unique vertex in the old graph. -/
structure Layout (a : Atom) (φ : V → Nat) (S : V → Prop) (E : V → V → Prop) : Prop where
  lab : ∀ x, φ x ∈ labels a
  unique : ∀ x y, S x → S y → correction a (φ x) ≠ 0 → φ x = φ y → x = y
  transition : ∀ x y, E x y → (φ x, φ y) ∈ rim a

def row (a : Atom) (φ : V → Nat) (i : Nat) (x : V) := (cols a (φ x)).testBit i = true

theorem hit_row (a : Atom) (φ : V → Nat) (i : Nat) (xs : List V) :
    (∃ x ∈ xs, row a φ i x) ↔ (hits a (xs.map φ)).testBit i = true := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    rw [List.map_cons, hits, Nat.testBit_or, Bool.or_eq_true, ← ih]
    simp [row]
    rw [or_comm]

theorem Layout.fresh (w : Layout a φ S E) {x : V} {xs : List V}
    (nd : (x :: xs).Nodup) (ok : ∀ y ∈ x :: xs, S y) :
    correction a (φ x) ≠ 0 → φ x ∉ xs.map φ := by
  intro hc hm
  obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
  have := w.unique x y (ok x (by simp)) (ok y (by simp [hy])) hc heq.symm
  exact (List.nodup_cons.mp nd).1 (this.symm ▸ hy)

variable [CommRing R]
attribute [local instance] Semiring.natCast

def rows (R : Type) [CommRing R] (a : Atom) (φ : V → Nat) : Rows R V :=
  (match a with | .cut => [0,1] | .k23 => [0,1,2,3,4,5]).map fun i => (1, row a φ i)

def distance (R : Type) [CommRing R] (a : Atom) (φ : V → Nat) (x y : V) : R :=
  (d a (φ x) (φ y) : R)

private theorem high_cut (φ : V → Nat) (i : Nat) (h : i ∈ [2,3,4,5]) :
    row .cut φ i = (fun _ => False) := by
  funext x
  apply propext
  simp only [row, cols]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> split <;> decide

theorem mass_card (p : (V → Prop) → Prop) (m : Nat) (hempty : ¬p (fun _ => False))
    (hp : ∀ i, p (row a φ i) ↔ m.testBit i = true) :
    mass (rows R a φ) p = (card m : R) := by
  have bit (i : Nat) :
      ((m.testBit i).toNat : R) = if p (row a φ i) then 1 else 0 := by
    simp only [hp]
    cases m.testBit i <;> simp [Semiring.natCast_zero, Semiring.natCast_one]
  unfold mass card
  simp only [Semiring.natCast_add, bit]
  cases a with
  | k23 =>
    simp only [rows, List.map_cons, List.map_nil, total]
    grind only
  | cut =>
    rw [high_cut φ 2 (by decide), high_cut φ 3 (by decide),
        high_cut φ 4 (by decide), high_cut φ 5 (by decide)]
    simp only [rows, List.map_cons, List.map_nil, total, if_neg hempty]
    grind only

theorem row_lam (w : Layout a φ S E) (x : V) :
    lam (k a : R) (rows R a φ) x = (correction a (φ x) : R) := by
  unfold lam
  rw [mass_card _ (cols a (φ x)) (by simp) (fun _ => Iff.rfl),
    column_total (w.lab x), Semiring.natCast_add]
  grind only

theorem row_lam_sum (w : Layout a φ S E) {xs : List V} (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, S x) :
    total (lam (k a : R) (rows R a φ)) xs = ((rep a (xs.map φ)).2 : R) := by
  induction xs with
  | nil => cases a <;> simp [total, rep, Semiring.natCast_zero]
  | cons x xs ih =>
    rw [total, row_lam w, ih (List.nodup_cons.mp nd).2 (List.forall_mem_cons.mp ok).2,
      List.map_cons, rep_cons (w.fresh nd ok), Semiring.natCast_add]
    grind only

theorem row_tight {x y : V} (h : (φ x, φ y) ∈ rim a ++ spoke a) :
    Tight (distance R a φ) (k a : R) (rows R a φ) x y := by
  have he := (edge_tight h).2.2.1
  unfold Tight distance
  rw [mass_card _ (common a (φ x, φ y)) (by simp) (by
    intro i; simp only [row, common, Nat.testBit_and, Bool.and_eq_true])]
  have hc := congrArg (fun n : Nat => (n : R)) he
  simp only [Semiring.natCast_add, L] at hc
  grind only

theorem row_value (w : Layout a φ S E) {xs : List V} (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, S x) :
    value (k a : R) (rows R a φ) xs =
    (card (hits a (xs.map φ)) : R) - k a - (rep a (xs.map φ)).2 := by
  unfold value
  rw [row_lam_sum w nd ok, mass_card _ (hits a (xs.map φ)) (by simp) (fun i => hit_row a φ i xs)]

theorem row_one (w : Layout a φ S E) {xs : List V} (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, S x) (u v : V) :
    base (k a : R) (rows R a φ) xs (fun H => H u ∧ H v) =
    (card (hits a (xs.map φ) ||| common a (φ u, φ v)) : R) - k a - (rep a (xs.map φ)).2 := by
  unfold base
  rw [row_lam_sum w nd ok, mass_card _ (hits a (xs.map φ) ||| common a (φ u, φ v)) (by simp)]
  intro i
  rw [hit_row, Nat.testBit_or, Bool.or_eq_true]
  simp only [common, row, Nat.testBit_and, Bool.and_eq_true]

theorem row_two (w : Layout a φ S E) {xs : List V} (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, S x) (u v s z : V) :
    base (k a : R) (rows R a φ) xs (fun H => (H u ∧ H v) ∨ (H s ∧ H z)) =
    (card (hits a (xs.map φ) ||| common a (φ u, φ v) ||| common a (φ s, φ z)) : R) -
      k a - (rep a (xs.map φ)).2 := by
  unfold base
  rw [row_lam_sum w nd ok, mass_card _
    (hits a (xs.map φ) ||| common a (φ u, φ v) ||| common a (φ s, φ z)) (by simp)]
  intro i
  rw [hit_row]
  simp only [common, row, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
    _root_.or_assoc]

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem row_metric (w : Layout a φ S E) : Metric (distance R a φ) := by
  constructor
  · intro x y; exact OrderedRing.natCast_nonneg
  · intro x
    simp only [distance, (metric (w.lab x) (w.lab x) (w.lab x)).1, Semiring.natCast_zero]
  · intro x y
    unfold distance
    rw [(metric (w.lab x) (w.lab y) (w.lab x)).2.1]
  · intro x y z
    unfold distance
    rw [← Semiring.natCast_add]
    exact OrderedRing.natCast_le_natCast_of_le _ _ (metric (w.lab x) (w.lab y) (w.lab z)).2.2

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [LE R] in
private theorem fee_cast (u v : V) (xs : List V) :
    fee (distance R a φ) xs u v =
    (price a (φ u, φ v) (decide (u ∈ xs)) : R) := by
  by_cases hu : u ∈ xs <;> simp [price, fee, hu, distance, L, Semiring.natCast_zero]

omit [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
private theorem allowed_map {u v : V} {xs : List V} (φ : V → Nat) (h : u ∈ xs ↔ v ∈ xs) :
    allowed (xs.map φ) (φ u, φ v) (decide (u ∈ xs)) := by
  intro hu
  have hx := _root_.of_decide_eq_true hu
  exact ⟨List.mem_map_of_mem hx, List.mem_map_of_mem (h.mp hx)⟩

private theorem shorter_cast (m n : Nat) :
    shorter (m : R) (n : R) = ((min m n : Nat) : R) := by
  by_cases h : m ≤ n
  · have h' := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ h
    rw [Nat.min_eq_left h, shorter, if_pos h']
  · have h' : ¬(m : R) ≤ n := fun h0 => h (OrderedRing.le_of_natCast_le_natCast _ _ h0)
    rw [Nat.min_eq_right (by omega : n ≤ m), shorter, if_neg h']

theorem row_tests (w : Layout a φ S E) : Tests (distance R a φ) S E (k a : R) (rows R a φ) := by
  constructor
  · intro h hh
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
    change (0:R) ≤ 1
    rw [← Semiring.natCast_one]
    exact OrderedRing.natCast_nonneg
  · intro x _
    rw [row_lam w]
    exact OrderedRing.natCast_nonneg
  · intro x y h
    exact row_tight (List.mem_append_left _ (w.transition _ _ h))
  · intro xs nd ok x hx y hy
    rw [row_value w nd ok]
    have hc := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
      (diameter_aux (w.lab x) (w.lab y) (List.mem_map_of_mem hx) (List.mem_map_of_mem hy))
    simp only [distance, Semiring.natCast_add] at hc ⊢
    grind only
  · intro xs nd ok u v he h x hx
    rw [row_one w nd ok, fee_cast]
    have hc := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
      (single_bound (w.transition _ _ he) (w.lab x) (List.mem_map_of_mem hx) (allowed_map φ h))
    simp only [twiceR, L, Semiring.natCast_mul, Semiring.natCast_add,
      ← Semiring.ofNat_eq_natCast 2, distance] at hc ⊢
    grind only
  · intro xs nd ok u v he h s z hf g
    rw [row_two w nd ok, fee_cast, fee_cast]
    have hc := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
      (double_bound (w.transition _ _ he) (w.transition _ _ hf) (allowed_map φ h) (allowed_map φ g))
    simp only [twiceD, straight, crossed, L, Semiring.natCast_mul, Semiring.natCast_add,
      ← Semiring.ofNat_eq_natCast 2, ← shorter_cast, distance] at hc ⊢
    grind only

theorem atom_joint (w : Layout a φ S E) :
    Joint (distance R a φ) S E (k a : R) (rows R a φ) :=
  (row_tests w).joint (row_metric w)

end
end K33e.Wheel
