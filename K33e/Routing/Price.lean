import K33e.Routing.Limit
import K33e.Decomposition.CutVertex
import K33e.Routing.Achievability

/-! Connecting graph decompositions to the price test on physical edges. -/
namespace K33e.Cost

open Protocol LP
variable {I E V : Type} {sessions : List I} {edges : List E} {ends : E → V × V}
    {src dst : I → V} {price : E → ℝ} {rate : I → ℝ} {cap : E → ℝ}

theorem cost_cons (edges : List E) (price : E → ℝ) {e : E} {p : List E} (out : e ∉ p) :
    cost edges price (e :: p) = cost edges price [e] + cost edges price p := by
  have event : ∀ a : E, incidence (R := ℝ) usesEdge (e :: p) a =
      incidence usesEdge [e] a + incidence usesEdge p a := by
    intro a
    by_cases h : a = e
    · subst a
      rw [incidence_mem List.mem_cons_self, incidence_mem List.mem_cons_self,
        incidence_not_mem out, add_zero]
    · have n : a ∉ [e] := by simp [h]
      rw [incidence_not_mem n,zero_add]
      by_cases l : a ∈ p
      · rw [incidence_mem (List.mem_cons_of_mem e l),incidence_mem l]
      · rw [incidence_not_mem (by simp [h,l]),incidence_not_mem l]
  simp only [cost,bill_eq,event,mul_add,List.sum_map_add]

theorem geodesic_of_min (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (hp : nonneg edges price) {x y : V} {p : List E} (path : Simple edges ends x y p)
    (attained : cost edges price p = LP.dist edges ends price x y) :
    Geodesic (LP.dist edges ends price) (edgeGraph edges ends) x y := by
  induction path with
  | stay => exact .stay _
  | @step u v z e p he hop ne tail fresh ih =>
    let d := LP.dist edges ends price
    have least : d v z ≤ cost edges price p := dist_le_cost price tail
    have one : d u v ≤ price e := by
      have b := dist_edge_le ends nd hp he
      rcases hop with h|h
      · rw [h] at b; exact b
      · rw [h] at b; exact (dist_symm conn hp u v).le.trans b
    rw [cost_cons _ _ (fun h => fresh _ h hop.touches_start),cost_single nd he] at attained
    change price e + cost edges price p = d u z at attained
    have triangle : d u z ≤ d u v + d v z := dist_triangle conn hp _ _ _
    have suffixEq : cost edges price p = d v z := by linarith
    have exactLen : d u z = d u v + d v z := by linarith
    exact .step ⟨e,he,hop⟩ (ih suffixEq) exactLen

theorem intrinsic (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (hp : nonneg edges price) :
    Intrinsic (LP.dist edges ends price) (edgeGraph edges ends) := by
  intro x y
  obtain ⟨p,h,e⟩ := dist_attained conn price x y
  exact geodesic_of_min conn nd hp (mem_routes.mp h) e

/-- Only the simple two-connected block theorem is still a premise here.
The reverse implication is unconditional and uses the same capacities. -/
theorem connected_iff (blocks : CutVertex.Blocks) (enum : Enumerated V)
    (free : JFree (edgeGraph edges ends)) (conn : LP.Connected edges ends)
    (nd : edges.Nodup) (ns : sessions.Nodup) :
    Achievable sessions edges ends src dst rate cap ↔
    path_feasible sessions edges (fun i => routes edges ends (src i) (dst i))
      usesEdge rate cap := by
  refine ⟨fun run => routing run conn nd ?_,Routing.achievable ns⟩
  intro p hp
  exact CutVertex.connected_with_loops blocks enum (edgeGraph_symm edges ends) free
    (fun x y _ _ => conn x y) (metric conn hp) (intrinsic conn nd hp)

end K33e.Cost
