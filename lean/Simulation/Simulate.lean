import Simulation.Race
import Simulation.Trials
import Simulation.Rates

/-!
# A finite feedback channel with side information

The transmitter knows x and the receiver knows z. They share a finite seed
independent of both inputs. Only a single B-ary message is transmitted.
The law of their agreement dominates the target conditional probability
up to a controlled factor wherever the likelihood ratio is small enough.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback

structure Simulator (X Z Y : Type) (B : ℕ) where
  S : Type
  finite : Fintype S
  seed : @Law S finite
  enc : X → S → Fin B × Y
  dec : Z → S → Fin B → Y

attribute [instance] Simulator.finite

variable {X Y Z : Type} {B : ℕ}

/-- The probability that both endpoints produce precisely y. -/
def Simulator.hit (c : Simulator X Z Y B) (x : X) (z : Z) (y : Y) : ℝ :=
  ∑ s, if (c.enc x s).2 = y ∧ c.dec z s (c.enc x s).1 = y then c.seed.p s else 0

theorem Simulator.hit_nonneg (c : Simulator X Z Y B) (x : X) (z : Z) (y : Y) :
    0 ≤ c.hit x z y := by
  refine Finset.sum_nonneg fun s _ => ?_
  split
  · exact c.seed.nonneg s
  · exact le_rfl

/-- A common choice of encoder and decoder works for all input pairs at once. -/
theorem simulate [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y]
    (p : X → Law Y) (q : Z → Law Y) (C e : ℝ) (hc : 0 ≤ C) (he : 0 < e)
    (hb : 0 < B) (h : C / (B : ℝ) ≤ e) :
    ∃ c : Simulator X Z Y B, ∀ x z y, (p x).p y ≤ C * (q z).p y →
      (p x).p y * (1 - 2*e) ≤ c.hit x z y := by
  letI : NeZero B := ⟨hb.ne'⟩
  let a : ℝ := (Fintype.card Y : ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hn : 0 ≤ a * C := mul_nonneg ha.le hc
  have small : a * C / (B : ℝ) ≤ a * e := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h ha.le
  obtain ⟨k, hk⟩ := score_exists score (fun _ _ => rfl) (fun _ _ _ => rfl)
    a (a * C / (B : ℝ)) e ha (div_nonneg hn (Nat.cast_nonneg B)) he small
  obtain ⟨T, ft, ν, candidate, accepts, reads, hits, accept, readBound, compatible⟩ :=
    trials p q C hc
  obtain ⟨S, fs, w, enc, dec, agreement⟩ :=
    race ν candidate accepts reads B (fun x => (p x).p)
      (fun x z y => (p x).p y ≤ C * (q z).p y)
      ha hn hits accept readBound compatible k
  refine ⟨⟨S, fs, w, enc, dec⟩, ?_⟩
  intro x z y good
  exact (mul_le_mul_of_nonneg_left hk ((p x).nonneg y)).trans (agreement x z y good)

/-- The diagonal contribution lower-bounds any nonnegative continuation
payoff. This form lets the caller keep the rest of a protocol unchanged. -/
theorem Simulator.payoff [Fintype Y] (c : Simulator X Z Y B) (x : X) (z : Z)
    (f : Y → Y → ℝ) (hf : ∀ u v, 0 ≤ f u v) :
    (∑ y, c.hit x z y * f y y) ≤
      ∑ s, c.seed.p s * f (c.enc x s).2 (c.dec z s (c.enc x s).1) := by
  simp only [hit, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  by_cases ok : c.dec z s (c.enc x s).1 = (c.enc x s).2
  · simp [ok, ite_mul]
  · have none (y : Y) :
        ¬ ((c.enc x s).2 = y ∧ c.dec z s (c.enc x s).1 = y) :=
      fun p => ok (p.2.trans p.1.symm)
    simp only [if_neg (none _), zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (c.seed.nonneg _) (hf _ _)

#print axioms simulate
#print axioms Simulator.payoff
end PaperTools.Feedback
end
