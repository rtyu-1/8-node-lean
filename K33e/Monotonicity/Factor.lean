import K33e.Monotonicity.Gain
import Mathlib.Data.ENNReal.Real

/-!
# Worst-case routing factor (proof of Theorem 2)

For each coded instance take the infimum of the feasible routing factors,
then take the supremum over instances. Work in the extended nonnegative
reals, so the proof needs neither an a priori uniform bound nor attainment.
-/

noncomputable section
namespace K33e
open LP Cost
open scoped Classical ENNReal

variable {E F V U : Type} [Fintype E] [Fintype F]

def requiredFactor {I : Type} [Fintype I] (ends : E → V × V)
    (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ) : ℝ≥0∞ :=
  let es : List E := Finset.univ.toList
  let sessions : List I := Finset.univ.toList
  sInf {b | ∃ a : ℝ, 0 ≤ a ∧ b = ENNReal.ofReal a ∧
    path_feasible sessions es (fun i => routes es ends (src i) (dst i))
      usesEdge rate (fun e => a * cap e)}

def routingFactor (ends : E → V × V) : ℝ≥0∞ :=
  sSup {b | ∃ (I : Type) (_ : Fintype I) (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ),
    (∀ i, src i ≠ dst i) ∧ (∀ e, 0 ≤ cap e) ∧
    SeededAchievable Finset.univ.toList Finset.univ.toList ends src dst rate cap ∧
    b = requiredFactor ends src dst rate cap}

/-- A strict counterexample at a given threshold bounds the worst case
from below, since a feasible flow at a smaller factor would still fit. -/
theorem GainAt.le_routingFactor {ends : E → V × V} {a : ℝ} (gain : GainAt ends a) :
    ENNReal.ofReal a ≤ routingFactor ends := by
  obtain ⟨I, fin, src, dst, rate, cap, distinct, pos, run, bad⟩ := gain
  apply le_trans (b := requiredFactor ends src dst rate cap)
  · apply le_sInf
    rintro _ ⟨b, _, rfl, flow, nonneg, demands, fits⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra! lt
    apply bad
    exact ⟨flow, nonneg, demands, fun e he =>
      (fits e he).trans (mul_le_mul_of_nonneg_right lt.le (pos e))⟩
  · apply le_sSup
    exact ⟨I, fin, src, dst, rate, cap, distinct, pos, run, rfl⟩

/-- Taking a minor cannot increase the supremum of the least capacity
multipliers required to route a coding-achievable rate vector. -/
theorem minor_routingFactor [Fintype V] (ends : E → V × V) (out : F → U × U)
    (minor : Minor (fun x y => ∃ e, Hop ends e x y) (fun x y => ∃ f, Hop out f x y)) :
    routingFactor ends ≤ routingFactor out := by
  apply sSup_le
  rintro _ ⟨I, fin, src, dst, rate, cap, distinct, pos, run, rfl⟩
  by_contra! gt
  obtain ⟨a, ha, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
  have gain : GainAt ends a := by
    refine ⟨I, fin, src, dst, rate, cap, distinct, pos, run, ?_⟩
    intro routed
    apply (not_le_of_gt hi)
    apply sInf_le
    exact ⟨a, ha, rfl, routed⟩
  exact (not_le_of_gt lo) (minor_gain_at ends out minor ha gain).le_routingFactor

/-- One multiplier must work for every coding-achievable vector of this
fixed network. Here the multiplier is restricted to a ≥ 1. -/
def regionFactor {I : Type} [Fintype I] (ends : E → V × V)
    (src dst : I → V) (cap : E → ℝ) : ℝ≥0∞ :=
  let es : List E := Finset.univ.toList
  let sessions : List I := Finset.univ.toList
  sInf {b | ∃ a : ℝ, 1 ≤ a ∧ b = ENNReal.ofReal a ∧
    ∀ rate : I → ℝ, SeededAchievable sessions es ends src dst rate cap →
      path_feasible sessions es (fun i => routes es ends (src i) (dst i))
        usesEdge rate (fun e => a * cap e)}

/-- The supremum of region factors over capacities and session lists. -/
def gamma (ends : E → V × V) : ℝ≥0∞ :=
  sSup {b | ∃ (I : Type) (_ : Fintype I) (src dst : I → V) (cap : E → ℝ),
    (∀ i, src i ≠ dst i) ∧ (∀ e, 0 ≤ cap e) ∧ b = regionFactor ends src dst cap}

private theorem regionFactor_le_gamma {I : Type} [Fintype I] (ends : E → V × V)
    (src dst : I → V) (cap : E → ℝ) (distinct : ∀ i, src i ≠ dst i) (pos : ∀ e, 0 ≤ cap e) :
    regionFactor ends src dst cap ≤ gamma ends := by
  apply le_sSup
  exact ⟨I, inferInstance, src, dst, cap, distinct, pos, rfl⟩

/-- A factor strictly above the vector supremum works for the whole
region. The empty session list accounts for the floor of one even when
there are no distinct terminals. Neither infimum needs to be attained. -/
theorem gamma_eq (ends : E → V × V) : gamma ends = max 1 (routingFactor ends) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨I, fin, src, dst, cap, distinct, pos, rfl⟩
    by_contra! gt
    obtain ⟨a, ha, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.mp gt
    have one : 1 ≤ a := by
      by_contra! h
      have le := ENNReal.ofReal_le_ofReal h.le
      rw [ENNReal.ofReal_one] at le
      exact (not_le_of_gt lo) (le.trans (le_max_left _ _))
    apply not_le_of_gt hi
    apply sInf_le
    refine ⟨a, one, rfl, ?_⟩
    intro rate run
    by_contra bad
    have gain : GainAt ends a := ⟨I, fin, src, dst, rate, cap, distinct, pos, run, bad⟩
    exact (not_le_of_gt lo) (gain.le_routingFactor.trans (le_max_right _ _))
  · apply max_le
    · let empty : Fin 0 → V := Fin.elim0
      refine le_trans ?_ (regionFactor_le_gamma ends empty empty (fun _ => 0)
        (fun i => Fin.elim0 i) (fun _ => le_rfl))
      apply le_sInf
      rintro _ ⟨a, ha, rfl, _⟩
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha
    · apply sSup_le
      rintro _ ⟨I, fin, src, dst, rate, cap, distinct, pos, run, rfl⟩
      refine le_trans ?_ (regionFactor_le_gamma ends src dst cap distinct pos)
      apply le_sInf
      rintro _ ⟨a, ha, rfl, all⟩
      apply sInf_le
      exact ⟨a, zero_le_one.trans ha, rfl, all rate run⟩

/-- Minor monotonicity for the full-region factor γ (proof of Theorem 2). -/
theorem minor_gamma [Fintype V] (ends : E → V × V) (out : F → U × U)
    (minor : Minor (fun x y => ∃ e, Hop ends e x y) (fun x y => ∃ f, Hop out f x y)) :
    gamma ends ≤ gamma out := by
  rw [gamma_eq, gamma_eq]
  exact max_le_max le_rfl (minor_routingFactor ends out minor)

end K33e
