import K33e.Protocol.Observations
import K33e.Information.Fano

/-!
# Encoders, decoders and the finite-block Fano bound

All probability spaces may vary with the block. A sender operates on the
quotient by its local observations, and a receiver decodes from its final
observations. Private random seeds occur among the independent inputs but
do not appear as demands in the final inequality.
-/

noncomputable section

namespace K33e.Protocol

open K33e.Probability
open scoped Classical

variable {I V A Ω : Type} [Fintype Ω] {D : Law Ω} {X : A → Setoid Ω}
  {W : Views V A} {edge : V → V → Prop}
  {e : Send V A ℝ} {es : List (Send V A ℝ)}

theorem Encoded.legal (enc : Encoded X edge W e) (D : Law Ω) :
    Legal (D.H X) edge W e := by
  refine ⟨enc.1, enc.causal D, ?_⟩
  obtain ⟨_, n, hn, cost, encode, he⟩ := enc
  rw [cost]
  apply D.inc_le_log _ _ _ n hn (fun a => encode (Quotient.mk _ a))
  rw [he]
  exact fun _ _ h => h

theorem Scheduled.causal (run : Scheduled X edge W es) (D : Law Ω) :
    Causal (D.H X) edge W es := by
  induction es generalizing W with
  | nil => exact True.intro
  | cons e es ih => exact ⟨run.1.legal D, ih run.2⟩

/-- A uniform message is recovered by a decoder with the stated error budget. -/
def Decoded (D : Law Ω) (X : A → Setoid Ω) (x : A) (S : A → Prop)
    (bits err : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ bits = Real.log n / Real.log 2 ∧
    (∀ a, D.mass (X x) a = (n : ℝ)⁻¹) ∧
    ∃ msg : Ω → Fin n, X x = Setoid.ker msg ∧
      ∃ decode : Quotient (view X S) → Fin n,
        D.error (fun a => decode (Quotient.mk _ a) = msg a) ≤ err

theorem Decoded.lower {x : A} {S : A → Prop} {bits err : ℝ}
    (dec : Decoded D X x S bits err) :
    (1 - err) * bits - 1 ≤ info (D.H X) x (blank A) S := by
  obtain ⟨n, hn, rfl, uniformMass, msg, he, decode, bound⟩ := dec
  have pos : 0 ≤ Real.log n / Real.log 2 := by
    apply div_nonneg _ Law.log_two_pos.le
    exact Real.log_nonneg (by exact_mod_cast hn)
  have entropy : D.entropy (X x) = Real.log n / Real.log 2 := by
    simp only [Law.entropy, uniformMass, Real.log_inv, neg_neg, Law.expect_const]
  have given : join (blank A) S = S := by
    funext a
    simp [join, blank]
  have fano := D.fano X x S n hn msg (by rw [he]; exact fun _ _ h => h)
    (fun a => decode (Quotient.mk _ a) = msg a) (by
      intro a b ha hb hab
      rw [he]
      exact ha.symm.trans ((congrArg decode (Quotient.sound hab)).trans hb))
  rw [info, given, inc_blank, entropy]
  linarith only [fano, mul_le_mul_of_nonneg_right bound pos]

/-- A block is specified by observations and functions on finite samples.
The label list is the concatenation of all session inputs and private seeds.
Every transmission, including any control symbol, has a fixed alphabet. -/
def Realized (edge : V → V → Prop) (sessions : List I) (src dst : I → V)
    (bits err : I → ℝ) (es : List (Send V A ℝ)) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (D : Law Ω) (X : A → Setoid Ω)
      (label : I → A) (seeds : List A) (source sink : A → V),
    let xs := sessions.map label ++ seeds
    let initial := start (fun a => a ∈ xs) source
    xs.Nodup ∧ ProductInputs D X (fun a => a ∈ xs) ∧ Scheduled X edge initial es ∧
    ∀ i ∈ sessions, source (label i) = src i ∧ sink (label i) = dst i ∧
      Decoded D X (label i) (finish initial es (dst i)) (bits i) (err i)

end K33e.Protocol
