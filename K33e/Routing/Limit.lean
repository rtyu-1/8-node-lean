import K33e.Protocol.Cost

/-! Convergence of the decoding lower bound and the priced channel budget.
The rates are obtained as limits of the actual message sizes in the blocks.
-/
noncomputable section
namespace K33e.Cost
open Protocol LP Filter Topology

variable {I E V : Type} {sessions : List I} {edges : List E} {ends : E → V × V}
    {src dst : I → V} {price : E → ℝ} {rate : I → ℝ} {cap : E → ℝ}

theorem bill_div (xs : List I) (w f : I → ℝ) (x : ℝ) :
    bill xs w f / x = bill xs w (fun i => f i / x) := by
  induction xs with
  | nil => simp [bill]
  | cons i xs ih => rw [bill, bill, add_div, ih, mul_div_assoc]

theorem bill_limit (xs : List I) (w : I → ℝ) (f : ℕ → I → ℝ) (g : I → ℝ)
    (h : ∀ i ∈ xs, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => bill xs w (f n)) atTop (𝓝 (bill xs w g)) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons i xs ih =>
    exact (tendsto_const_nhds.mul (h i List.mem_cons_self)).add
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem padded_limit {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ c + ε) :
    Tendsto (fun n => max (u n) c) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · exact fun a ha => Eventually.of_forall (fun _ => ha.trans_le (le_max_right _ _))
  · intro b hb
    filter_upwards [h ((b-c)/2) (by linarith)] with n hn
    exact max_lt (by linarith) hb

theorem Achievable.rates (run : Achievable sessions edges ends src dst rate cap) :
    nonneg sessions rate := by
  obtain ⟨bits,err,used,blocks,r,_,_⟩ := run
  intro i hi
  apply ge_of_tendsto (r i hi)
  apply Eventually.of_forall
  intro n
  obtain ⟨A,es,_,p,_⟩ := blocks n
  exact div_nonneg (p.nonneg i hi).1 (Nat.cast_nonneg _)

theorem asymptotic (run : Achievable sessions edges ends src dst rate cap)
    (hp : nonneg edges price) (w : I → ℝ)
    (finite : ∀ bits err used, Block sessions edges ends src dst bits err used →
      bill sessions w (fun i => (1 - err i) * bits i - 1) ≤ bill edges price used) :
    bill sessions w rate ≤ bill edges price cap := by
  obtain ⟨bits,err,used,blocks,r,z,budget⟩ := run
  let lower : ℕ → I → ℝ :=
    fun n i => ((1 - err n i) * bits n i - 1) / (n : ℝ)
  let upper : ℕ → E → ℝ :=
    fun n e => max (used n e / (n : ℝ)) (cap e)
  have left : ∀ i ∈ sessions, Tendsto (fun n => lower n i) atTop (𝓝 (rate i)) := by
    intro i hi
    have a : Tendsto (fun n => 1 - err n i) atTop (𝓝 (1 - (0:ℝ))) :=
      tendsto_const_nhds.sub (z i hi)
    have b := (a.mul (r i hi)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [lower, sub_div, mul_div_assoc, sub_zero, one_mul] using b
  have right : ∀ e ∈ edges, Tendsto (fun n => upper n e) atTop (𝓝 (cap e)) :=
    fun e he => padded_limit (budget e he)
  apply le_of_tendsto_of_tendsto (bill_limit _ w lower _ left) (bill_limit _ price upper _ right)
  apply Eventually.of_forall
  intro n
  have up := div_le_div_of_nonneg_right (finite _ _ _ (blocks n)) (Nat.cast_nonneg (α := ℝ) n)
  rw [bill_div,bill_div] at up
  exact up.trans (bill_le edges price _ _ hp (fun _ _ => le_max_left _ _))

/-- Certificate interface independent of the number or ordering of sessions. -/
def Certified (edges : List E) (ends : E → V × V) : Prop :=
  ∀ price : E → ℝ, nonneg edges price →
    PriceBound (edgeGraph edges ends) (dist edges ends price)

theorem routing (run : Achievable sessions edges ends src dst rate cap)
    (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (cert : Certified edges ends) :
    path_feasible sessions edges (fun i => routes edges ends (src i) (dst i))
      usesEdge rate cap := by
  apply (routing_iff _ _ _ _ _ _ _ run.rates conn).mpr
  intro p hp
  exact asymptotic run hp _ (fun _ _ _ => block_price conn nd hp (cert p hp))

end K33e.Cost
