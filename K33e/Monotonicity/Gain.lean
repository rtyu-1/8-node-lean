import K33e.Monotonicity.Plan
import K33e.Monotonicity.Replay
import K33e.Monotonicity.Gap
import K33e.Protocol.GeneralSeed

/-!
# Coding advantage lifts from a minor (Theorem 2)

Simulate each minor edge along a walk between branch representatives.
Assign each host edge the sum of the capacities of the simulated edges,
counting repeated traversals. The two directions share that same budget.
The pullback of a separating pseudometric is constant on each branch.
Consequently the capacity-price product and every demand distance are
preserved, even when routing is given a fixed capacity multiplier.
-/

noncomputable section
namespace K33e
open LP Cost Filter Topology
open scoped Classical

variable {I E F V U : Type} {sessions : List I}
    {es : List E} {ends : E → V × V} {fs : List F} {out : F → U × U}
    {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}

namespace Lift

/-- The same linear map takes block usage to host usage and limiting
capacities to host capacities. No convergence of the edge loads is needed. -/
theorem Plan.achievable {place : V → U} {M : E → F → ℝ}
    (plan : Plan es ends fs out place M) (nd : es.Nodup)
    (run : Achievable sessions es ends src dst rate cap) :
    Achievable sessions fs out (place ∘ src) (place ∘ dst) rate (capacities es M cap) := by
  obtain ⟨bits, err, used, blocks, r, z, budget⟩ := run
  refine ⟨bits, err, fun n => capacities es M (used n), fun n => plan.block nd (blocks n),
    r, z, ?_⟩
  intro a _ ε pos
  let padded (n : ℕ) (e : E) := max (used n e / (n : ℝ)) (cap e)
  have lim : Tendsto (fun n => bill es (fun e => M e a) (padded n))
      atTop (𝓝 (capacities es M cap a)) :=
    bill_limit es _ padded cap (fun e he => padded_limit (budget e he))
  filter_upwards [lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ pos))] with n hn
  refine le_trans ?_ hn.le
  unfold capacities
  rw [bill_div]
  exact bill_le es _ _ _ (fun e he => plan.nonneg e he a) (fun _ _ => le_max_left _ _)

private theorem bill_exchange (es : List E) (fs : List F) (M : E → F → ℝ)
    (cap : E → ℝ) (w : F → ℝ) :
    bill fs w (capacities es M cap) = bill es (fun e => bill fs w (M e)) cap := by
  induction es with
  | nil => simp [capacities, Cost.bill_eq]
  | cons e es ih =>
    have exp : capacities (e :: es) M cap =
        fun f => cap e * M e f + 1 * capacities es M cap f := by
      funext f
      simp only [capacities, bill, one_mul, mul_comm (cap e)]
    rw [bill_comm fs, exp, bill_linear fs _ (M e) (capacities es M cap) w (cap e) 1
      (fun _ => rfl), one_mul, bill_comm fs (capacities es M cap), ih, bill_comm fs (M e)]
    simp only [bill, mul_comm (cap e)]

private theorem bill_scale (es : List E) (w cap : E → ℝ) (a : ℝ) :
    bill es w (fun e => a * cap e) = a * bill es w cap := by
  induction es with
  | nil => simp [bill]
  | cons e es ih =>
    simp only [bill, ih, mul_add]
    ring

/-- Fix the demands, rates and any nonnegative multiplier of the routing
capacities. A strict separation on the minor persists at that multiplier.
The host may be disconnected and may contain unused edges. -/
theorem transfer (enum : Enumerated V) (nd : es.Nodup) (nf : fs.Nodup)
    (minor : Minor (edgeGraph es ends) (edgeGraph fs out))
    {a : ℝ} (ha : 0 ≤ a) (run : SeededAchievable sessions es ends src dst rate cap)
    (bad : ¬ path_feasible sessions es (fun i => routes es ends (src i) (dst i))
      usesEdge rate (fun e => a * cap e)) :
    ∃ (place : V → U) (capacity : F → ℝ), Function.Injective place ∧
      nonneg fs capacity ∧
      SeededAchievable sessions fs out (place ∘ src) (place ∘ dst) rate capacity ∧
      ¬ path_feasible sessions fs (fun i => routes fs out (place (src i)) (place (dst i)))
        usesEdge rate (fun f => a * capacity f) := by
  have achieved := seeded_iff.mp run
  have caps := cap_nonneg achieved
  obtain ⟨d, m, gap⟩ := metric_gap_of_nonneg enum nd achieved.rates
    (fun e he => mul_nonneg ha (caps e he)) bad
  haveI : Nonempty V := by
    cases sessions with
    | nil =>
      have pos := bill_nonneg es (fun e => d (ends e).1 (ends e).2) (fun e => a * cap e)
        (fun _ _ => m.nonneg _ _) (fun e he => mul_nonneg ha (caps e he))
      exact False.elim ((not_lt_of_ge pos) gap)
    | cons i _ => exact ⟨src i⟩
  obtain ⟨place, proj, M, inv, plan, exact_price⟩ := minor_plan minor nf m
  let w (x y : U) := d (proj x) (proj y)
  have mw : Protection.Metric w :=
    ⟨fun _ _ => m.nonneg _ _, fun _ => m.diag _, fun _ _ => m.sym _ _,
      fun _ _ _ => m.tri _ _ _⟩
  have host := plan.achievable nd achieved
  refine ⟨place, capacities es M cap, inv.injective, cap_nonneg host, seeded_iff.mpr host,
    no_routes nf mw ?_⟩
  rw [bill_scale, bill_exchange, bill_comm es _ cap, bill_ext es cap _ _
    (fun e he => exact_price e he), bill_comm es cap]
  rw [bill_scale] at gap
  simpa only [w, inv _] using gap

end Lift

/-- A coding rate vector that still cannot be routed after scaling every
edge capacity by a. Different sessions may share endpoints. -/
def GainAt [Fintype E] (ends : E → V × V) (a : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ),
    (∀ i, src i ≠ dst i) ∧ (∀ e, 0 ≤ cap e) ∧
    let es : List E := Finset.univ.toList
    let sessions : List I := Finset.univ.toList
    SeededAchievable sessions es ends src dst rate cap ∧
    ¬ path_feasible sessions es (fun i => routes es ends (src i) (dst i))
      usesEdge rate (fun e => a * cap e)

def AdmitsGain [Fintype E] (ends : E → V × V) : Prop := GainAt ends 1

/-- The threshold form implies monotonicity at every fixed capacity factor. -/
theorem minor_gain_at [Fintype V] [Fintype E] [Fintype F]
    (ends : E → V × V) (out : F → U × U)
    (minor : Minor (fun x y => ∃ e, Hop ends e x y) (fun x y => ∃ f, Hop out f x y))
    {a : ℝ} (ha : 0 ≤ a) (gain : GainAt ends a) : GainAt out a := by
  obtain ⟨I, fin, src, dst, rate, cap, distinct, _, run, bad⟩ := gain
  have enum : Enumerated V := ⟨Finset.univ.toList, by simp⟩
  have full : Minor (edgeGraph Finset.univ.toList ends) (edgeGraph Finset.univ.toList out) := by
    have eq {X Y : Type} [Fintype X] (f : X → Y × Y) :
        edgeGraph Finset.univ.toList f = (fun x y => ∃ e, Hop f e x y) := by
      funext x y
      simp [edgeGraph]
    rw [eq ends, eq out]
    exact minor
  obtain ⟨p, c, inj, pos, ok, fail⟩ := Lift.transfer enum (Finset.nodup_toList _)
    (Finset.nodup_toList _) full ha run bad
  exact ⟨I, fin, p ∘ src, p ∘ dst, rate, c, fun i h => distinct i (inj h),
    fun f => pos f (by simp), ok, fail⟩

/-- Theorem 2. If a minor admits a coding advantage, the original graph
admits a coding advantage. Physical edge IDs specify both undirected graphs. -/
theorem minor_monotonicity [Fintype V] [Fintype U] [Fintype E] [Fintype F]
    (ends : E → V × V) (out : F → U × U)
    (minor : Minor (fun x y => ∃ e, Hop ends e x y) (fun x y => ∃ f, Hop out f x y))
    (gain : AdmitsGain ends) : AdmitsGain out :=
  minor_gain_at ends out minor zero_le_one gain

end K33e
