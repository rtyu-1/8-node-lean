import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import K33e.Protocol.Interface

/-!
# Finite laws and entropy in bits

The sample type is the support of the law. An observation is identified by
the equivalence relation of indistinguishability of two samples. This lets
symbols, input messages and complete local views use different alphabets.
-/

noncomputable section

namespace K33e.Probability

open scoped Classical

variable {Ω A : Type}

/-- The joint observation of a family of labels. -/
def view (X : A → Setoid Ω) (S : A → Prop) : Setoid Ω where
  r a b := ∀ i, S i → (X i).r a b
  iseqv := {
    refl := fun a i _ => (X i).iseqv.refl a
    symm := fun h i hi => (X i).iseqv.symm (h i hi)
    trans := fun h k i hi => (X i).iseqv.trans (h i hi) (k i hi)
  }

/-- Joint observation of two variables. -/
def pair (X Z : Setoid Ω) : Setoid Ω where
  r a b := X.r a b ∧ Z.r a b
  iseqv := {
    refl := fun a => ⟨X.iseqv.refl a, Z.iseqv.refl a⟩
    symm := fun h => ⟨X.iseqv.symm h.1, Z.iseqv.symm h.2⟩
    trans := fun h k => ⟨X.iseqv.trans h.1 k.1, Z.iseqv.trans h.2 k.2⟩
  }

theorem view_insert (X : A → Setoid Ω) (x : A) (S : A → Prop) :
    view X (Protocol.insert x S) = pair (X x) (view X S) := by
  apply Setoid.ext
  intro a b
  constructor
  · exact fun h => ⟨h x (.inl rfl), fun i hi => h i (.inr hi)⟩
  · intro h i hi
    rcases hi with rfl | hi
    · exact h.1
    · exact h.2 i hi

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1

namespace Law

variable [Fintype Ω] (D : Law Ω)

def expect (f : Ω → ℝ) : ℝ := ∑ a, D.p a * f a

def mass (Z : Setoid Ω) (a : Ω) : ℝ :=
  D.expect (fun b => if Z.r a b then 1 else 0)

def entropy (Z : Setoid Ω) : ℝ :=
  D.expect (fun a => -Real.log (D.mass Z a)) / Real.log 2

def H (X : A → Setoid Ω) (S : A → Prop) : ℝ := D.entropy (view X S)

theorem expect_const (c : ℝ) : D.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, D.total, one_mul]

theorem expect_congr {f g : Ω → ℝ} (h : ∀ a, f a = g a) : D.expect f = D.expect g :=
  congrArg D.expect (funext h)

theorem expect_mono {f g : Ω → ℝ} (h : ∀ a, f a ≤ g a) : D.expect f ≤ D.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (D.pos a).le

theorem expect_le {f : Ω → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : D.expect f ≤ c :=
  (D.expect_mono (g := fun _ => c) h).trans_eq (D.expect_const c)

theorem expect_sub (f g : Ω → ℝ) :
    D.expect (fun a => f a - g a) = D.expect f - D.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_add (f g : Ω → ℝ) :
    D.expect (fun a => f a + g a) = D.expect f + D.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mul (f : Ω → ℝ) (c : ℝ) :
    D.expect (fun a => f a * c) = D.expect f * c := by
  simp only [expect, ← mul_assoc, Finset.sum_mul]

theorem expect_div (f : Ω → ℝ) (c : ℝ) :
    D.expect (fun a => f a / c) = D.expect f / c := by
  simp only [div_eq_mul_inv, expect_mul]

theorem expect_swap (f : Ω → Ω → ℝ) :
    D.expect (fun a => D.expect (f a)) = D.expect (fun b => D.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mass_pos (Z : Setoid Ω) (a : Ω) : 0 < D.mass Z a := by
  unfold mass expect
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := a) ?_ (Finset.mem_univ a))
  · simp only [if_pos (Z.iseqv.refl a), mul_one]
    exact D.pos a
  · intro b _
    exact mul_nonneg (D.pos b).le (by by_cases h : Z.r a b <;> simp [h])

theorem mass_eq (Z : Setoid Ω) {a b : Ω} (h : Z.r a b) : D.mass Z a = D.mass Z b := by
  apply D.expect_congr
  intro c
  have he : Z.r a c ↔ Z.r b c :=
    ⟨Z.iseqv.trans (Z.iseqv.symm h), Z.iseqv.trans h⟩
  simp only [he]

theorem entropy_eq {X Y : Setoid Ω} (h : ∀ a b, X.r a b ↔ Y.r a b) :
    D.entropy X = D.entropy Y := congrArg D.entropy (Setoid.ext h)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem entropy_mono {X Y : Setoid Ω} (h : ∀ a b, Y.r a b → X.r a b) :
    D.entropy X ≤ D.entropy Y := by
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  apply D.expect_mono
  intro a
  apply neg_le_neg
  apply Real.log_le_log (D.mass_pos Y a)
  apply D.expect_mono
  intro b
  by_cases hb : Y.r a b
  · simp only [if_pos hb, if_pos (h a b hb), le_refl]
  · simp only [if_neg hb]
    split <;> simp

theorem entropy_nonneg (X : Setoid Ω) : 0 ≤ D.entropy X := by
  apply div_nonneg _ log_two_pos.le
  refine (D.expect_const 0).symm.le.trans (D.expect_mono ?_)
  intro a
  apply neg_nonneg.mpr
  have hm : D.mass X a ≤ 1 := D.expect_le (by intro b; split <;> simp)
  simpa only [Real.log_one] using Real.log_le_log (D.mass_pos X a) hm

end Law
end K33e.Probability
