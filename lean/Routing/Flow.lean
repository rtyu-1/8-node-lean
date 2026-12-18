import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Undirected fractional multicommodity flow

A physical edge has a name and two endpoints. A negative flow traverses
that edge backwards. Its absolute value counts towards the shared budget.
Parallel edges and repeated terminal pairs are kept distinct.

The feasible divergence vectors form a compact convex set. If the target
were outside it, a separating functional would give one potential per
commodity. The maximum absolute potential difference is a semimetric.
Putting each edge's entire budget into a maximizing commodity attains its
price, contradicting strict separation. No path enumeration is needed.
-/

noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow

variable {V I E : Type} [Fintype V] [Fintype I] [Fintype E]

structure Price (d : V → V → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ d u v
  diag : ∀ u, d u u = 0
  symm : ∀ u v, d u v = d v u
  triangle : ∀ u v w, d u v ≤ d u w + d w v

/-- A unit of supply in one commodity at one physical node. -/
def point (i : I) (u : V) : I → V → ℝ :=
  fun j v => if j = i then (if v = u then 1 else 0) else 0

def budget (c : E → ℝ) : Set (E → I → ℝ) :=
  {f | ∀ e, ∑ i, |f e i| ≤ c e}

def supply (s t : I → V) (r : I → ℝ) : I → V → ℝ :=
  ∑ i, r i • (point i (s i) - point i (t i))

def net (a b : E → V) (f : E → I → ℝ) : I → V → ℝ :=
  ∑ e, ∑ i, f e i • (point i (a e) - point i (b e))

/-- Equality of net outflow to supply is pointwise in commodity and vertex. -/
def Routes (s t : I → V) (a b : E → V) (r : I → ℝ) (c : E → ℝ) : Prop :=
  ∃ f : E → I → ℝ, f ∈ budget c ∧ net a b f = supply s t r

section
omit [Fintype V]

omit [Fintype E] in
private theorem compact_budget (c : E → ℝ) : IsCompact (budget (I := I) c) := by
  let hi : E → I → ℝ := fun e _ => c e
  have closed : IsClosed (budget (I := I) c) := by
    unfold budget
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro e
    apply isClosed_le _ continuous_const
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_apply e)).abs
  apply (isCompact_Icc (a := -hi) (b := hi)).of_isClosed_subset closed
  intro f hf
  have h : ∀ e i, |f e i| ≤ c e := fun e i =>
    (single_le_sum (f := fun j => |f e j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (hf e)
  exact ⟨fun e i => (abs_le.mp (h e i)).1,fun e i => (abs_le.mp (h e i)).2⟩

private theorem convex_image (c : E → ℝ) (a b : E → V) :
    Convex ℝ (net a b '' budget (I := I) c) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ x y hx hy hxy
  refine ⟨x • f + y • g, ?_, ?_⟩
  · intro e
    calc
      _ ≤ ∑ i, (x * |f e i| + y * |g e i|) := by
        apply sum_le_sum
        intro i _
        change |x * f e i + y * g e i| ≤ _
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
      _ ≤ x * c e + y * c e := by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hf e) hx)
          (mul_le_mul_of_nonneg_left (hg e) hy)
      _ = _ := by rw [← add_mul,hxy,one_mul]
  · simp only [net, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      sum_add_distrib, smul_sum, smul_smul]

private theorem closed_image (c : E → ℝ) (a b : E → V) :
    IsClosed (net a b '' budget (I := I) c) := by
  have cont : Continuous (net (I := I) a b) := by
    unfold net
    exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp (continuous_apply _)).smul continuous_const
  exact ((compact_budget c).image cont).isClosed

section
omit [Fintype E]
variable [Nonempty I] (p : I → V → ℝ)

/-- The semimetric associated to a family of potentials. -/
def dist (u v : V) := univ.sup' univ_nonempty (fun i => |p i u - p i v|)

theorem potential_le (i : I) (u v : V) : |p i u - p i v| ≤ dist p u v :=
  le_sup' (fun j => |p j u - p j v|) (mem_univ i)

theorem price_dist : Price (dist p) where
  nonneg u v := (abs_nonneg _).trans (potential_le p (Classical.arbitrary I) u v)
  diag u := by simp [dist]
  symm u v := by
    unfold dist
    simp_rw [abs_sub_comm (p _ u) (p _ v)]
  triangle u v w := by
    apply sup'_le
    intro i _
    exact (abs_sub_le (p i u) (p i w) (p i v)).trans
      (add_le_add (potential_le p i u w) (potential_le p i w v))

/-- The edgewise support function, with an explicit maximizing flow. -/
private theorem best (u v : V) (x : ℝ) (hx : 0 ≤ x) :
    ∃ f : I → ℝ, (∑ i, |f i|) ≤ x ∧
      (∑ i, f i * (p i u - p i v)) = dist p u v * x := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) (fun i => |p i u - p i v|)
  change dist p u v = _ at hj
  rw [hj]
  by_cases pos : 0 ≤ p j u - p j v
  · refine ⟨fun i => if i = j then x else 0, ?_, ?_⟩
    · simp [apply_ite abs,abs_of_nonneg hx]
    · simp [abs_of_nonneg pos,mul_comm]
  · refine ⟨fun i => if i = j then -x else 0, ?_, ?_⟩
    · simp [apply_ite abs,abs_of_nonneg hx]
    · simp [abs_of_nonpos (le_of_not_ge pos),mul_comm]
      ring

end
end

/-- Price inequalities imply simultaneous routing with no loss in rates. -/
theorem route (s t : I → V) (a b : E → V) (r : I → ℝ) (c : E → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e)
    (h : ∀ d, Price d → ∑ i, d (s i) (t i) * r i ≤ ∑ e, d (a e) (b e) * c e) :
    Routes s t a b r c := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨0, ?_, ?_⟩
    · intro e; simpa using hc e
    · ext i; exact isEmptyElim i
  | inr occupied =>
    change supply s t r ∈ net a b '' budget c
    by_contra bad
    obtain ⟨L,z,below,above⟩ := geometric_hahn_banach_closed_point
      (convex_image c a b) (closed_image c a b) bad
    let p : I → V → ℝ := fun i u => L (point i u)
    choose f hf maximize using fun e => best p (a e) (b e) (c e) (hc e)
    have small : L (net a b f) < z := below _ ⟨f,hf,rfl⟩
    have big : L (supply s t r) ≤ L (net a b f) := by
      simp only [supply,net,map_sum,map_smul,map_sub,smul_eq_mul]
      refine le_trans ?_ ((h _ (price_dist p)).trans ?_)
      · apply sum_le_sum
        intro i _
        rw [mul_comm (r i)]
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (potential_le p i (s i) (t i))) (hr i)
      · exact le_of_eq (sum_congr rfl (fun e _ => (maximize e).symm))
    exact (not_lt_of_ge big) (small.trans above)

private def test (p : I → V → ℝ) : (I → V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, ∑ v, x i v * p i v
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' k x := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

private theorem test_point (p : I → V → ℝ) (i : I) (u : V) :
    test p (point i u) = p i u := by
  change ∑ j, ∑ v, point i u j v * p j v = _
  rw [sum_eq_single i]
  · simp [point]
  · intro j _ hj
    simp [point,hj]
  · simp

/-- Every routing obeys all the price inequalities. This direction does
not require a separate sign assumption on demands or capacities. -/
theorem Routes.bound {s t : I → V} {a b : E → V} {r : I → ℝ} {c : E → ℝ}
    (h : Routes s t a b r c) (d : V → V → ℝ) (hd : Price d) :
    ∑ i, d (s i) (t i) * r i ≤ ∑ e, d (a e) (b e) * c e := by
  obtain ⟨f,hf,eq⟩ := h
  let p : I → V → ℝ := fun i u => d u (t i)
  have lipschitz (i : I) (u v : V) : |p i u - p i v| ≤ d u v := by
    obtain left := hd.triangle u (t i) v
    obtain right := hd.triangle v (t i) u
    rw [hd.symm v u] at right
    unfold p
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ = test p (supply s t r) := by
      simp only [supply,map_sum,map_smul,map_sub,smul_eq_mul,test_point,p,hd.diag,sub_zero]
      exact sum_congr rfl (fun i _ => mul_comm _ _)
    _ = test p (net a b f) := by rw [eq]
    _ ≤ _ := by
      simp only [net,map_sum,map_smul,map_sub,smul_eq_mul,test_point]
      apply sum_le_sum
      intro e _
      apply le_trans _ (mul_le_mul_of_nonneg_left (hf e) (hd.nonneg (a e) (b e)))
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (lipschitz i (a e) (b e)) (abs_nonneg _)

theorem route_iff (s t : I → V) (a b : E → V) (r : I → ℝ) (c : E → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Routes s t a b r c ↔ ∀ d, Price d →
      ∑ i, d (s i) (t i) * r i ≤ ∑ e, d (a e) (b e) * c e :=
  ⟨fun h => h.bound,route s t a b r c hr hc⟩

end PaperTools.Flow
