import K33e.Routing.Forwarding

/-!
# Fractional routing yields zero-error achievable codes

Round each nonnegative path flow down independently at block length n.
This respects the shared capacity of each undirected edge for every n.
The rounding loss per route is less than one bit.
-/

noncomputable section

namespace K33e.Protocol.Routing

open K33e.LP K33e.Cost Filter Topology

variable {I E V : Type} {edges : List E} {ends : E → V × V}
  {sessions : List I} {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}

def rounded (n : ℕ) (r : ℝ) := ⌊(n : ℝ) * r⌋₊

theorem rounded_le (n : ℕ) {r : ℝ} (h : 0 ≤ r) :
    (rounded n r : ℝ) ≤ n * r :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h)

theorem rounded_limit {r : ℝ} (h : 0 ≤ r) :
    Tendsto (fun n : ℕ => (rounded n r : ℝ) / n) atTop (𝓝 r) := by
  have small : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => r - 1 / (n : ℝ)) atTop (𝓝 r) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := r)).sub small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    have avg := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor ((n : ℝ) * r)).le np.le
    rw [sub_div, mul_div_cancel_left₀ _ np.ne'] at avg
    exact avg
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ np, mul_comm]
    exact rounded_le n h

theorem rounded_sum {P : Type} (ps : List P) (f : P → ℝ) (h : nonneg ps f) :
    Tendsto (fun n : ℕ => bill ps (fun _ => 1) (fun p => (rounded n (f p) : ℝ)) / n)
      atTop (𝓝 (bill ps (fun _ => 1) f)) := by
  induction ps with
  | nil =>
    simp only [bill, zero_div]
    exact tendsto_const_nhds
  | cons p ps ih =>
    have hp := rounded_limit (h p List.mem_cons_self)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [bill, one_mul, add_div]
    exact hp.add ht

private theorem scaled_sum {J : Type} (js : List J) (w f g : J → ℝ) (n : ℕ)
    (hw : nonneg js w) (h : ∀ j ∈ js, f j ≤ (n : ℝ) * g j) :
    bill js w f ≤ n * bill js w g := by
  induction js with
  | nil => simp only [bill, mul_zero, le_refl]
  | cons j js ih =>
    have head := mul_le_mul_of_nonneg_left (h j List.mem_cons_self) (hw j List.mem_cons_self)
    have tail := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
      (fun i hi => h i (List.mem_cons_of_mem _ hi))
    rw [bill, bill, mul_add, mul_left_comm (n : ℝ)]
    exact add_le_add head tail

/-- Forwarding realizes arbitrary feasible simple path flows without using
a connectivity hypothesis or spending any error probability. -/
theorem achievable_of_paths {paths : I → List (List E)} (nd : sessions.Nodup)
    (simple : ∀ i ∈ sessions, ∀ p ∈ paths i, Simple edges ends (src i) (dst i) p)
    (hf : path_feasible sessions edges paths usesEdge rate cap) :
    Achievable sessions edges ends src dst rate cap := by
  obtain ⟨f, pos, delivered, loads⟩ := hf
  let k (n : ℕ) (i : I) (p : List E) := rounded n (f i p)
  refine ⟨fun n => volume paths (k n), fun _ _ => 0, fun n e => (n : ℝ) * cap e,
    ?_, ?_, (fun _ _ => tendsto_const_nhds), ?_⟩
  · intro n
    obtain ⟨A, es, ok, protocol, used⟩ :=
      integral_block paths (k n) sessions src dst nd simple
    refine ⟨A, es, ok, protocol, ?_⟩
    intro e he
    refine (used e he).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (loads e he)
      (Nat.cast_nonneg n)))
    apply scaled_sum _ _ _ _ n (fun _ _ => zero_le_one)
    intro i hi
    apply scaled_sum _ _ _ _ n
    · exact fun p _ => incidence_nonneg _ _ _
    · intro p hp
      exact rounded_le n (pos i hi p hp)
  · intro i hi
    rw [← delivered i hi]
    exact rounded_sum _ _ (pos i hi)
  · intro e _ ε hε
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [mul_div_cancel_left₀ _ np.ne']
    exact le_add_of_nonneg_right hε.le

theorem achievable (nd : sessions.Nodup)
    (hf : path_feasible sessions edges (fun i => routes edges ends (src i) (dst i))
      usesEdge rate cap) :
    Achievable sessions edges ends src dst rate cap :=
  achievable_of_paths nd (fun _ _ _ hp => mem_routes.mp hp) hf

end K33e.Protocol.Routing
