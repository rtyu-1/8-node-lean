import Std
open Lean.Grind Std
open Lean.Grind.AddCommMonoid
namespace NoAxioms
section Sum
variable {M : Type} [AddCommMonoid M] [LE M] [IsPreorder M] [OrderedAdd M]
theorem addRight {a b : M} (h : a ≤ b) (c : M) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]
  exact (OrderedAdd.add_le_left_iff c).mp h

theorem sumLE {a b c d : M} (h : a ≤ b) (j : c ≤ d) : a+c ≤ b+d :=
  le_trans ((OrderedAdd.add_le_left_iff c).mp h) (addRight j b)

theorem sumRows {A : Type} (l : List A) (x y : A → M) (h : ∀ i, x i ≤ y i) :
    (l.map x).sum ≤ (l.map y).sum := by
  induction l with
  | nil => exact IsPreorder.le_refl _
  | cons i is ih =>
    exact sumLE (h i) ih
#print axioms addRight
#print axioms sumLE
#print axioms sumRows
end Sum

section Product
variable {M : Type} [CommRing M] [LE M] [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M]
omit [CommRing M] [IsLinearOrder M] [OrderedRing M] in
theorem lower {x y : M} (h : x < y) : x ≤ y := ((LawfulOrderLT.lt_iff x y).mp h).1

theorem product [DecidableLE M] {x y c : M} (h : x ≤ y) (hc : 0 ≤ c) : c*x ≤ c*y :=
  Decidable.byCases (p := y ≤ x)
    (fun rev => Eq.subst (motive := fun y => c*x ≤ c*y) (le_antisymm h rev) (IsPreorder.le_refl _))
    (fun nrev => Decidable.byCases (p := c ≤ 0)
      (fun hz => Eq.subst (motive := fun c => c*x ≤ c*y) (le_antisymm hc hz)
        (Eq.subst (motive := fun v => (0:M)*x ≤ v)
          ((Semiring.zero_mul x).trans (Semiring.zero_mul y).symm) (IsPreorder.le_refl _)))
      (fun hn => lower (OrderedRing.mul_lt_mul_of_pos_left
        ((LawfulOrderLT.lt_iff _ _).mpr ⟨h,nrev⟩)
        ((LawfulOrderLT.lt_iff _ _).mpr ⟨hc,hn⟩))))

theorem cost [DecidableLE M] {A : Type} (l : List A) (w x y : A → M)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ y i) :
    (l.map (fun i => w i * x i)).sum ≤ (l.map (fun i => w i * y i)).sum :=
  sumRows l _ _ (fun i => product (h i) (hw i))
#print axioms lower
#print axioms product
#print axioms cost
end Product

section Swap
variable {M : Type} [AddCommMonoid M] [LE M] [IsPreorder M] [OrderedAdd M]
theorem cancel {a b c d e : M} (h : c + d ≤ a + e) (j : b + e ≤ c + d) : b ≤ a :=
  (OrderedAdd.add_le_left_iff e).mpr (le_trans j h)
omit [LE M] [IsPreorder M] [OrderedAdd M] in
theorem swap {a b c d : M} : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [add_assoc a b, ← add_assoc b c, add_comm b c, add_assoc c b, ← add_assoc a c]
#print axioms cancel
#print axioms swap
end Swap
end NoAxioms
