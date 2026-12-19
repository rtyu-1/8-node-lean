import K33e.Protocol.Cost
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Arbitrary independent randomness

The seed can encode all private and public coins. The message sizes and
the list of priced sends are fixed before drawing it. For almost every
seed the conditional protocol is realized on a finite message space.
Only the per-session conditional error budgets need to be integrable.

For a finite list of sessions one can select a single seed whose total
error is no larger than its mean. Each session's error is bounded by that
same total. This does not require choosing one seed for every block length.
-/

noncomputable section
namespace K33e

open MeasureTheory Filter Topology

namespace Protocol

variable {I V A : Type} {edge : Graph V} {sessions : List I} {src dst : I → V}
  {bits err : I → ℝ} {es : List (Send V A ℝ)}

/-- An arbitrary probability space for the independent seed, with a common
schedule and common message sizes in all realizations. -/
def Seeded (edge : Graph V) (sessions : List I) (src dst : I → V)
    (bits err : I → ℝ) (es : List (Send V A ℝ)) : Prop :=
  ∃ (C : Type) (_ : MeasurableSpace C) (μ : Measure C) (_ : IsProbabilityMeasure μ)
      (e : C → I → ℝ),
    (∀ᵐ c ∂μ, Realized edge sessions src dst bits (e c) es) ∧
    ∀ i ∈ sessions, Integrable (fun c => e c i) μ ∧ (∫ c, e c i ∂μ) ≤ err i

theorem Realized.seeded (run : Realized edge sessions src dst bits err es) :
    Seeded edge sessions src dst bits err es := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun _ => err,
    Eventually.of_forall (fun _ => run), ?_⟩
  exact fun i _ => ⟨integrable_const _, by simp⟩

private theorem select_seed {C : Type} [MeasurableSpace C]
    {μ : Measure C} [IsProbabilityMeasure μ] {P : C → Prop} {F : C → ℝ}
    (ok : ∀ᵐ c ∂μ, P c) (hf : Integrable F μ) : ∃ c, P c ∧ F c ≤ ∫ x, F x ∂μ := by
  let a := ∫ x, F x ∂μ
  by_contra no
  have pos : ∀ᵐ c ∂μ, 0 < F c - a := ok.mono fun c hc =>
    sub_pos.mpr (lt_of_not_ge (fun h => no ⟨c, hc, h⟩))
  have zero : (∫ c, F c - a ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const a)]
    simp [a]
  have eq : ∀ᵐ c ∂μ, F c - a = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (f := fun c => F c - a)
      (pos.mono (fun _ h => h.le)) (hf.sub (integrable_const a))).mp zero
  obtain ⟨_, hp, he⟩ := (pos.and eq).exists
  exact hp.ne' he

private theorem average_error {C : Type} [MeasurableSpace C] {μ : Measure C}
    (e : C → I → ℝ) (xs : List I)
    (avg : ∀ i ∈ xs, Integrable (fun c => e c i) μ ∧ (∫ c, e c i ∂μ) ≤ err i) :
    Integrable (fun c => (xs.map (e c)).sum) μ ∧
      (∫ c, (xs.map (e c)).sum ∂μ) ≤ (xs.map err).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨⟨hi, le⟩, tail⟩ := List.forall_mem_cons.mp avg
    obtain ⟨ht, bound⟩ := ih tail
    simp only [List.map_cons, List.sum_cons]
    exact ⟨hi.add ht, by rw [integral_add hi ht]; exact add_le_add le bound⟩

private theorem common_budget {e : I → ℝ}
    (run : Realized edge sessions src dst bits e es)
    (total : (sessions.map e).sum ≤ (sessions.map err).sum) :
    Realized edge sessions src dst bits (fun _ => (sessions.map err).sum) es := by
  have nonneg : ∀ x ∈ sessions.map e, 0 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (run.randomized.nonneg i hi).2
  obtain ⟨Ω, fin, D, X, label, seeds, source, sink, nd, prod, schedule, dec⟩ := run
  refine ⟨Ω, fin, D, X, label, seeds, source, sink, nd, prod, schedule, ?_⟩
  intro i hi
  obtain ⟨hs, ht, n, hn, size, masses, msg, ker, decode, bound⟩ := dec i hi
  exact ⟨hs, ht, n, hn, size, masses, msg, ker, decode,
    bound.trans ((List.single_le_sum nonneg _ (List.mem_map_of_mem hi)).trans total)⟩

/-- Fixing the seed preserves the entire event list and all alphabets. -/
theorem Seeded.fix (run : Seeded edge sessions src dst bits err es) :
    Realized edge sessions src dst bits (fun _ => (sessions.map err).sum) es := by
  obtain ⟨C, space, μ, prob, e, valid, avg⟩ := run
  obtain ⟨int, bound⟩ := average_error e sessions avg
  obtain ⟨c, conditional, cost⟩ := select_seed valid int
  exact common_budget conditional (cost.trans bound)

/-- The same seed selection for an explicitly enumerated finite law. -/
theorem Randomized.fix (run : Randomized edge sessions src dst bits err es) :
    Realized edge sessions src dst bits (fun _ => (sessions.map err).sum) es := by
  obtain ⟨C, fin, D, e, valid, avg⟩ := run
  have ne : (Finset.univ : Finset C).Nonempty := by
    by_contra empty
    have total := D.total
    rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at total
    exact zero_ne_one total
  let F (c : C) := (sessions.map (e c)).sum
  obtain ⟨c, _, lo⟩ := Finset.exists_min_image Finset.univ F ne
  have first : F c ≤ D.expect F :=
    (D.expect_const (F c)).symm.le.trans (D.expect_mono (fun x => lo x (Finset.mem_univ x)))
  have upper (xs : List I) (h : ∀ i ∈ xs, D.expect (fun c => e c i) ≤ err i) :
      D.expect (fun c => (xs.map (e c)).sum) ≤ (xs.map err).sum := by
    induction xs with
    | nil => simp [D.expect_const]
    | cons i xs ih =>
      obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
      simp only [List.map_cons, List.sum_cons, D.expect_add]
      exact add_le_add head (ih tail)
  exact common_budget (valid c) (first.trans (upper sessions avg))

end Protocol

namespace Cost
open Protocol

variable {I E V : Type} {sessions : List I} {edges : List E} {ends : E → V × V}
    {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}

/-- The seed space and its law may change at every block length. -/
def SeededBlock (sessions : List I) (edges : List E) (ends : E → V × V) (src dst : I → V)
    (bits err : I → ℝ) (used : E → ℝ) : Prop :=
  ∃ (A : Type) (es : List (Event E V A)),
    (∀ m ∈ es, Legal edges ends m) ∧
    Seeded (LP.edgeGraph edges ends) sessions src dst bits err (es.map Prod.snd) ∧
    ∀ e ∈ edges, load es e ≤ used e

def SeededAchievable (sessions : List I) (edges : List E) (ends : E → V × V)
    (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ) : Prop :=
  ∃ (bits err : ℕ → I → ℝ) (used : ℕ → E → ℝ),
    (∀ n, SeededBlock sessions edges ends src dst (bits n) (err n) (used n)) ∧
    (∀ i ∈ sessions, Tendsto (fun n => bits n i / (n : ℝ)) atTop (𝓝 (rate i))) ∧
    (∀ i ∈ sessions, Tendsto (fun n => err n i) atTop (𝓝 0)) ∧
    ∀ e ∈ edges, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, used n e / (n : ℝ) ≤ cap e + ε

private theorem total_error {err : ℕ → I → ℝ}
    (h : ∀ i ∈ sessions, Tendsto (fun n => err n i) atTop (𝓝 0)) :
    Tendsto (fun n => (sessions.map (err n)).sum) atTop (𝓝 0) := by
  induction sessions with
  | nil => exact tendsto_const_nhds
  | cons i xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    simpa only [List.map_cons, List.sum_cons, zero_add] using head.add (ih tail)

/-- This equivalence holds on any network, with no forbidden-minor assumption. -/
theorem seeded_iff :
    SeededAchievable sessions edges ends src dst rate cap ↔
      Achievable sessions edges ends src dst rate cap := by
  constructor
  · rintro ⟨bits, err, used, blocks, rates, vanish, budget⟩
    refine ⟨bits, fun n _ => (sessions.map (err n)).sum, used, ?_, rates,
      fun _ _ => total_error vanish, budget⟩
    intro n
    obtain ⟨A, es, legal, run, load⟩ := blocks n
    exact ⟨A, es, legal, run.fix.randomized, load⟩
  · rintro ⟨bits, err, used, blocks, rates, vanish, budget⟩
    refine ⟨bits, fun n _ => (sessions.map (err n)).sum, used, ?_, rates,
      fun _ _ => total_error vanish, budget⟩
    intro n
    obtain ⟨A, es, legal, run, load⟩ := blocks n
    exact ⟨A, es, legal, run.fix.seeded, load⟩

end Cost
end K33e
