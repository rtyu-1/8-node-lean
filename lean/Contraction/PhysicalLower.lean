import Routing.CapacityInput

/-!
# Finite zero-error prices on an arbitrary contracted network

A surviving direction labels an undirected physical link. Both orientations
can use that link, with a single price and a single load. Different labels
with the same endpoints are parallel links. All coding sites are blocks.
The cost test below quantifies over finite protocols alone, with no error
parameter and no assumption on the graph of demands.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net
open Feedback NCC41.Paper.Bound Flow.Physical

/-- A lower bound on the cost of every finite zero-error code on the
contracted graph. Each use of a link pays for the full wire alphabet.
The block labels are natural numbers. A walk may traverse the same
link several times, as in the physical model of the capacity theorem. -/
def FiniteLower (base : Diagram) (a : Child ℝ) (links : List ℕ) : Prop :=
  ∀ (g : Diagram), g.ids = base.ids → g.src = source base a → g.dst = sink base a →
  ∀ (D L : ℕ → ℕ) (letter : ∀ t, Inputs g D → Fin (L t))
    (paths : ℕ → List (↥links.toFinset × Bool)),
    (∀ i, 0 < D i) → Protocol g D L letter →
    (∀ t < g.length, Walk (fun e : links.toFinset => orig base a e)
      (fun e => dest base a e) (g.sender (g.dir t)) (g.receiver (g.dir t)) (paths t)) →
    bill g.ids a.coeff (fun i => Real.log (D i) / Real.log 2) ≤
      ∑ e : links.toFinset, a.price e * (g.events.map fun t =>
        Flow.Physical.charge (Pairing.sendCost (fun t => Fin (L t)) t) e (paths t)).sum

/-- Use every surviving direction as an undirected link label. -/
def PhysicalLower (base : Diagram) (a : Child ℝ) : Prop :=
  FiniteLower base a a.dirs

variable {base : Diagram} {a : Child ℝ}

private theorem relabel {V E : Type} {x y : E → V} {u v : V} {p : List (E × Bool)}
    (f : V → ℕ) (h : Walk x y u v p) :
    Walk (fun e => f (x e)) (fun e => f (y e)) (f u) (f v) p := by
  induction h with
  | stay => exact .stay _
  | forward e _ ih => exact .forward e ih
  | backward e _ ih => exact .backward e ih

/-- A fixed linear inequality on all finite protocols passes to the
achievable region. This step uses neither routing nor error conversion. -/
theorem physical_closure {S : Finset ℕ} {φ : ℕ → S} {r c : ℕ → ℝ}
    (geo : Geometry base a) (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d)
    (coeff : ∀ i ∈ base.ids, 0 ≤ a.coeff i) (lower : PhysicalLower base a)
    (edge : ∀ e ∈ a.dirs, orig base a e ∈ S ∧ dest base a e ∈ S)
    (fixed : ∀ u ∈ S, (φ u).val = u)
    (code : Achievable S φ {base with src := source base a, dst := sink base a}
      (fun e : a.dirs.toFinset => φ (orig base a e)) (fun e => φ (dest base a e)) r
      (fun e => c e)) :
    bill base.ids a.coeff r ≤ bill a.dirs a.price c := by
  let B := (base.ids.map a.coeff).sum
  let R := bill base.ids a.coeff r
  let C := bill a.dirs a.price c
  have bound (δ : ℝ) (hδ : 0 < δ) : R - B * δ ≤ C := by
    obtain ⟨net,N,D,L,letter,paths,ids,src,dst,loc,n,size,run,plan,near⟩ := code.2 δ hδ
    change net.ids = base.ids at ids
    have path (t : ℕ) (ht : t < net.length) :
        Walk (fun e : a.dirs.toFinset => orig base a e) (fun e => dest base a e)
          (net.sender (net.dir t)) (net.receiver (net.dir t)) (paths t) := by
      have h := relabel Subtype.val (plan.follows t ht)
      obtain ⟨hs,hd⟩ := loc.arcs _ (net.used t ht)
      have left : (fun e : a.dirs.toFinset => (φ (orig base a e)).val) =
          (fun e : a.dirs.toFinset => orig base a e) :=
        funext fun e => fixed _ (edge e (List.mem_toFinset.mp e.property)).1
      have right : (fun e : a.dirs.toFinset => (φ (dest base a e)).val) =
          (fun e : a.dirs.toFinset => dest base a e) :=
        funext fun e => fixed _ (edge e (List.mem_toFinset.mp e.property)).2
      rw [left,right,fixed _ hs,fixed _ hd] at h
      exact h
    have finite := lower net ids src dst D L letter paths size run path
    rw [ids] at finite near
    have hN : (0 : ℝ) < N := by exact_mod_cast n
    apply le_of_mul_le_mul_left _ hN
    refine le_trans ?_ (finite.trans ?_)
    · have expand : R - B * δ = (base.ids.map fun i => a.coeff i * (r i - δ)).sum := by
        unfold R B bill
        simp only [mul_sub,← List.sum_map_mul_right]
        rw [← List.sum_toFinset _ base.ids_unique, ← List.sum_toFinset _ base.ids_unique,
          ← List.sum_toFinset _ base.ids_unique, Finset.sum_sub_distrib]
      unfold bill
      rw [expand,← List.sum_map_mul_left, ← List.sum_toFinset _ base.ids_unique,
        ← List.sum_toFinset _ base.ids_unique]
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (near i (List.mem_toFinset.mp hi))
        (coeff i (List.mem_toFinset.mp hi))
    · unfold C bill
      rw [← Flow.list_sum a.dirs geo.unique (fun i => a.price i * c i),Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      rw [mul_left_comm (N : ℝ)]
      exact mul_le_mul_of_nonneg_left (plan.shared e) (prices e (List.mem_toFinset.mp e.property))
  have hB : 0 ≤ B := List.sum_nonneg (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact coeff i hi)
  change R ≤ C
  by_contra! gap
  have pos := div_pos (sub_pos.mpr gap) (add_pos_of_nonneg_of_pos hB zero_lt_one)
  linarith only [bound _ pos,pos,mul_div_cancel₀ (R - C)
    (add_pos_of_nonneg_of_pos hB zero_lt_one).ne']

end PaperTools.Net
