import Simulation.Blocks

/-! From physical child codes with vanishing block error to a local inequality. -/
noncomputable section
namespace PaperTools.Feedback
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {base g : Diagram} {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}
    {a : Child ℝ} {K L : Bits}

local notation "p" => (g.data μ v)

theorem price_sum (g : Diagram) (μ : Law Ω) (v : ℕ → Ω → ℕ)
    (a : Child ℝ) (K L : Bits) (d : ℕ) (hd : d ∈ a.dirs) :
    totalRate g (price g μ v a K L) d =
      (g.data μ v).q d (a.boundary (a.block ((g.data μ v).receiver d))) K -
      (g.data μ v).q d (a.boundary (a.block ((g.data μ v).sender d))) L := by
  let D := g.data μ v
  unfold totalRate Data.q
  change ((D.symbol d).map _).sum = ((D.symbol d).map _).sum - ((D.symbol d).map _).sum
  have ids (t : ℕ) (ht : t ∈ D.symbol d) : g.dir t = d :=
    (NoiseBudget.mem_directions (g := g) ht).2
  generalize D.symbol d = ts at *
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := ids t List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun u hu => ids u (List.mem_cons_of_mem t hu))]
    unfold price
    simp only [h,if_pos hd]
    ring

/-- Each child lower bound concerns ordinary messages and wire alphabets.
The input code, feedback simulation and derandomization are all internal. -/
theorem upgrade (sg : Pairing.SameGraph base g) (run : Executes g μ v) (geo : Geometry g a)
    (lower : VanishingLower base a) (w : ℝ) (K L : Bits)
    (ok : Pairing.Permitted (g.data μ v) (.contract w a K L)) :
    Pairing.LocalBound (g.data μ v) (.contract w a K L) := by
  obtain ⟨_,_,_,ord,cross⟩ := ok
  have hsrc : ∀ i ∈ g.ids, 0 ≤ selected K L (p).r i := by
    intro i hi
    rw [selected_value (g := g) ord i hi]
    split
    · have h := (ent_laws μ v).mono [] (g.value i)
      rwa [(ent_laws μ v).zero,zero_join] at h
    · exact le_rfl
  have hrate : ∀ t < g.length, g.dir t ∈ a.dirs → 0 ≤ price g μ v a K L t :=
    fun t ht _ => (stage run geo ord t ht).nonneg
  have h := lower g sg _ _ hsrc hrate (blocks run geo ord cross)
  simp only [Pairing.LocalBound]
  rw [selectedBill]
  refine h.trans_eq ?_
  unfold bill charge
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  exact congrArg (a.price d * ·) (price_sum g μ v a K L d hd)

#print axioms price_sum
#print axioms upgrade
end PaperTools.Feedback
