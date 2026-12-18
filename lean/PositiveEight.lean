import PositiveContraction
import RayCatalog

/-!
# Eight coding sites with error removal at fixed positive capacities

In the merge step, invoke the smaller routing theorem on each graph
with a fixed, positive capacity vector. Apply the metric cost inequality
there. The scalar limit in price_of_fixed removes the slack. The final
network itself may have zero capacities.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Positive
open Merger Feedback NCC41.Paper.Bound
open Net (Through Classification Done)

/-- The induction hypothesis supplies the needed cost bound for every
strictly positive capacity vector on at most k coding sites. -/
theorem small (leq : LangbergEffros) {k : ℕ} (ih : Through k) : Merger.Small k := by
  intro base a S d count met geo msg edge g same r rates hr ht blocks
  have geo' : Geometry g a := {
    unique := geo.unique
    directions := by simpa only [same.arcs,same.sender,same.receiver] using geo.directions
    boundary := by simpa only [same.sender,same.receiver] using geo.boundary
    source := by simpa only [same.ids,same.sender,same.src] using geo.source }
  have msg' : ∀ i ∈ g.ids, source g a i ∈ S ∧ sink g a i ∈ S ∧
      a.coeff i = d (source g a i) (sink g a i) := by
    simpa only [source,sink,same.ids,same.src,same.dst] using msg
  have edge' : ∀ e ∈ a.dirs, orig g a e ∈ S ∧ dest g a e ∈ S ∧
      a.price e = d (orig g a e) (dest g a e) := by
    simpa only [orig,dest,same.sender,same.receiver] using edge
  have nonneg (e : ℕ) (he : e ∈ a.dirs) : 0 ≤ a.price e :=
    (met.nonneg _ (edge' e he).1 _ (edge' e he).2.1).trans_eq (edge' e he).2.2.symm
  apply price_of_fixed (S := S) leq geo' nonneg
    (fun i hi => ⟨(msg' i hi).1,(msg' i hi).2.1⟩)
    (fun e he => ⟨(edge' e he).1,(edge' e he).2.1⟩) hr ht blocks
  intro φ fixed c pos coded
  have routed := ih S a.dirs.toFinset S φ {g with src := source g a, dst := sink g a}
    _ _ r (fun e => c e) count hr (fun e => (pos _ (List.mem_toFinset.mp e.property)).le) coded
  let price : S → S → ℝ := fun u v => d u v
  have prices : Flow.Price price := {
    nonneg := fun u v => met.nonneg u u.property v v.property
    diag := fun u => met.diag u u.property
    symm := fun u v => met.symm u u.property v v.property
    triangle := fun u v w => met.triangle u u.property v v.property w w.property }
  refine le_trans (le_of_eq ?_) ((Flow.Routed.bound routed price prices).trans_eq ?_)
  · unfold bill
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    obtain ⟨hs,hd,hc⟩ := msg' i hi
    change a.coeff i * r i = d (φ (source g a i)) (φ (sink g a i)) * r i
    rw [hc,fixed _ hs,fixed _ hd]
  · rw [Flow.list_sum a.dirs geo.unique
      (fun e => price (φ (orig g a e)) (φ (dest g a e)) * c e)]
    unfold bill
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    obtain ⟨hs,hd,hc⟩ := edge' e he
    unfold price
    rw [hc,fixed _ hs,fixed _ hd]

/-- Reuse the same certified representatives and the same classification
theorem at every step. Only the proof of the smaller cost bound changes. -/
theorem advance {n : ℕ} {ms : List NCC41.Metric} (leq : LangbergEffros)
    (ih : Through n) (classif : Classification (n+1) ms) (cert : Done (n+1) ms) :
    Through (n+1) := by
  intro V E _ _ S φ base a b r c count hr hc coded
  by_cases previous : S.card ≤ n
  · exact ih V E S φ base a b r c previous hr hc coded
  have order : S.card = n+1 := by omega
  have est : Flow.Estimate S := by
    intro g Ω inst μ v loc run d hd
    exact classif.price (cert.prices (small leq ih)) order d hd g Ω μ v loc run
  exact Flow.transfer est hr hc coded.coded

variable {ms7 ms8 : List NCC41.Metric}

theorem eight (leq : LangbergEffros) (six : Through 6)
    (c7 : Classification 7 ms7) (c8 : Classification 8 ms8)
    (h7 : Done 7 ms7) (h8 : Done 8 ms8) : Through 8 :=
  advance leq (advance leq six c7 h7) c8 h8

theorem eight_physical {V E : Type} [Fintype V] [Fintype E]
    {S : Finset ℕ} {φ : ℕ → V} {base : Diagram} {a b : E → V}
    {r : ℕ → ℝ} {c : E → ℝ} (leq : LangbergEffros) (six : Through 6)
    (c7 : Classification 7 ms7) (c8 : Classification 8 ms8)
    (h7 : Done 7 ms7) (h8 : Done 8 ms8)
    (count : S.card ≤ 8) (place : Flow.Placement S φ base)
    (hr : ∀ i ∈ base.ids, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Flow.Physical.Achievable S φ base a b r c ↔ Flow.PathRouted φ base a b r c :=
  ⟨fun h => (Flow.routed_paths_iff hr hc).mp (eight leq six c7 c8 h7 h8
    V E S φ base a b r c count hr hc h),
    fun h => h.achievable place⟩

#print axioms small
#print axioms advance
#print axioms eight
#print axioms eight_physical

end PaperTools.Positive
