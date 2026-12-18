import Contraction.Innovation
import Entropy.Conditional

/-!
# Decoding a message from a boundary transcript

Equality of entropies under refinement forbids any splitting of a
positive-mass fiber into two positive-mass parts. This gives pointwise
decoding on the support, which is needed when simulating each block.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback

open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {Ω : Type} [Fintype Ω] {μ : Law Ω}

theorem refinement_exact {R S : Ω → Ω → Prop} (hs : Equivalence S)
    (sub : ∀ a b, S a b → R a b) (h : H μ S = H μ R)
    {w w' : Ω} (hw : 0 < μ.p w) (hw' : 0 < μ.p w')
    (eq : R w w') : S w w' := by
  by_contra ne
  have point (a b : Ω) :
      (if S a b then μ.p b else 0) ≤ (if R a b then μ.p b else 0) := by
    by_cases s : S a b
    · rw [if_pos s, if_pos (sub a b s)]
    rw [if_neg s]
    split
    · exact μ.nonneg b
    · exact le_rfl
  have strict : mass μ S w < mass μ R w := by
    apply Finset.sum_lt_sum (fun b _ => point w b)
    exact ⟨w', Finset.mem_univ _, by rw [if_neg ne, if_pos eq]; exact hw'⟩
  have loss : H μ R < H μ S := by
    apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    apply Finset.sum_lt_sum
    · intro i _
      rcases (μ.nonneg i).eq_or_lt with hi | hi
      · simp only [← hi, zero_mul, le_refl]
      apply mul_le_mul_of_nonneg_left _ hi.le
      apply neg_le_neg
      exact Real.log_le_log (mass_pos μ hs hi) (Finset.sum_le_sum fun b _ => point i b)
    · refine ⟨w, Finset.mem_univ _, ?_⟩
      apply mul_lt_mul_of_pos_left _ hw
      exact neg_lt_neg (Real.log_lt_log (mass_pos μ hs hw) strict)
  exact (not_lt_of_ge h.le) loss

theorem agree_of_zero_entropy {v : ℕ → Ω → ℕ} {known message : Mask}
    (h : ent μ v (join known message) = ent μ v known)
    {w w' : Ω} (hw : 0 < μ.p w) (hw' : 0 < μ.p w')
    (eq : agree v known w w') : agree v message w w' := by
  have all := refinement_exact (μ := μ) (R := agree v known)
    (agree_equiv v (join known message))
    (fun a b hab => ((agree_join v known message a b).mp hab).1) h hw hw' eq
  exact ((agree_join v known message w w').mp all).2

/-- The full boundary of the destination block determines each retained
message, even if the transcript also depended on discarded inputs. -/
theorem recovered {g : Diagram} {v : ℕ → Ω → ℕ} {a : Child ℝ}
    (run : Executes g μ v) (geo : Geometry g a)
    {i : ℕ} (hi : i ∈ g.ids)
    (cross : a.block (node (g.src i)) ≠ a.block (node (g.dst i)))
    {w w' : Ω} (hw : 0 < μ.p w) (hw' : 0 < μ.p w')
    (eq : agree v (g.tape (a.boundary (a.block (node (g.dst i)))) g.events) w w') :
    agree v (g.value i) w w' := by
  apply agree_of_zero_entropy _ hw hw' eq
  exact Innovation.recover run geo (i := i) hi cross

#print axioms recovered

end PaperTools.Feedback
end
