import K33e.Capacity.Parallel
import K33e.Routing.Achievability

/-! Rescale a code by changing block lengths and fill unused capacity with
independent one-hop sessions. -/
noncomputable section
namespace K33e.Capacity
open Protocol.Routing Cost Filter Topology
open scoped Classical
variable {I E V : Type} {is : List I} {es : List E} {ends : E → V × V}
  {s t : I → V} {r : I → ℝ} {b : E → ℝ}

/-- The subsequence floor(a n) preserves vanishing errors. Edge loads
are only assumed to satisfy eventual upper bounds. -/
theorem scale {a : ℝ} (ha : 0 < a) (code : Achievable is es ends s t r b) :
    Achievable is es ends s t (fun i => a * r i) (fun e => a * b e) := by
  obtain ⟨bits, err, used, blocks, rates, vanish, caps⟩ := code
  let k (n : ℕ) := rounded n a
  have grow : Tendsto (fun n : ℕ => (n : ℝ) * a) atTop atTop :=
    Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop
  have inf : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp grow
  have ratio : Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 a) := rounded_limit ha.le
  have eq (n : ℕ) (pos : 0 < k n) (y : ℝ) :
      ((k n : ℝ) / n) * (y / k n) = y / n := by
    rw [div_mul_div_comm, mul_comm (n : ℝ), mul_div_mul_left _ _ (by positivity)]
  refine ⟨bits ∘ k, err ∘ k, used ∘ k, fun n => blocks _, ?_,
    fun i hi => (vanish i hi).comp inf, ?_⟩
  · intro i hi
    apply (ratio.mul ((rates i hi).comp inf)).congr'
    filter_upwards [inf.eventually (eventually_gt_atTop 0)] with n hn
    exact eq n hn _
  · intro e he ε pos
    have lim := ratio.mul ((padded_limit (caps e he)).comp inf)
    filter_upwards [lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ pos)),
      inf.eventually (eventually_gt_atTop 0)] with n hl hn
    refine le_trans ?_ (le_of_lt hl)
    change used (k n) e / n ≤ _
    rw [← eq n hn]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

theorem fit [Fintype E] (b c : E → ℝ) (pos : ∀ e, 0 < c e) :
    ∃ a : ℝ, 0 < a ∧ ∀ e, a * b e ≤ c e := by
  have small : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eventually : ∀ᶠ n : ℕ in atTop, ∀ e, (1 / (n : ℝ)) * b e ≤ c e := by
    apply Filter.eventually_all.mpr
    intro e
    have lim := small.mul_const (b e)
    rw [zero_mul] at lim
    exact (lim.eventually (gt_mem_nhds (pos e))).mono fun _ h => le_of_lt h
  obtain ⟨n, hn, good⟩ := ((eventually_gt_atTop 0).and eventually).exists
  exact ⟨1 / (n : ℝ), by positivity, good⟩

theorem bill_all [Fintype I] (w f : I → ℝ) :
    LP.bill (ids I) w f = ∑ i, w i * f i := by
  rw [Cost.bill_eq, ← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

theorem direct [Fintype E] (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (d : E → ℝ) (pos : ∀ e, 0 ≤ d e) :
    Achievable (ids E) (ids E) ends (fun e => (ends e).1) (fun e => (ends e).2) d d := by
  apply achievable_of_paths (paths := fun e => [[e]]) (Finset.nodup_toList _)
  · intro i _ p hp
    obtain rfl := List.mem_singleton.mp hp
    exact LP.Simple.step (by simp) (.inl rfl) (loopless i) .stay (by simp)
  · refine ⟨fun e _ => d e, fun i _ _ _ => pos i, fun i _ => by simp [LP.bill], ?_⟩
    intro e _
    rw [bill_all, Finset.sum_eq_single e]
    · simp [LP.bill, LP.incidence_mem (List.mem_cons_self (a := e) (l := []))]
    · intro i _ ne
      have h : e ∉ [i] := by simp [Ne.symm ne]
      simp [LP.bill, LP.incidence_not_mem h]
    · simp

end K33e.Capacity
