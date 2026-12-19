import K33e.Protocol.Replay
import K33e.Routing.PathMetric
import K33e.Information.Diameter
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Physical edge budgets

Events carry an edge identity in addition to their oriented endpoints.
Consequently two directions share one budget even on a multigraph.
-/

noncomputable section
namespace K33e.Cost

open Protocol LP Filter Topology
open scoped Classical
variable {I E V A : Type}

abbrev Event (E V A : Type) := E × Send V A ℝ

def Legal (edges : List E) (ends : E → V × V) (m : Event E V A) :=
  m.1 ∈ edges ∧ Hop ends m.1 m.2.sender m.2.receiver ∧ 0 ≤ m.2.cost

def load (es : List (Event E V A)) (e : E) : ℝ :=
  (es.map fun m => if m.1 = e then m.2.cost else 0).sum

def Block (sessions : List I) (edges : List E) (ends : E → V × V) (src dst : I → V)
    (bits err : I → ℝ) (used : E → ℝ) : Prop :=
  ∃ (A : Type) (es : List (Event E V A)),
    (∀ m ∈ es, Legal edges ends m) ∧
    Randomized (edgeGraph edges ends) sessions src dst bits err (es.map Prod.snd) ∧
    ∀ e ∈ edges, load es e ≤ used e

/-- Block n has duration n. The eventually condition is the upper limit
condition and does not require edge usage itself to converge. -/
def Achievable (sessions : List I) (edges : List E) (ends : E → V × V)
    (src dst : I → V) (rate : I → ℝ) (cap : E → ℝ) : Prop :=
  ∃ (bits err : ℕ → I → ℝ) (used : ℕ → E → ℝ),
    (∀ n, Block sessions edges ends src dst (bits n) (err n) (used n)) ∧
    (∀ i ∈ sessions, Tendsto (fun n => bits n i / (n : ℝ)) atTop (𝓝 (rate i))) ∧
    (∀ i ∈ sessions, Tendsto (fun n => err n i) atTop (𝓝 0)) ∧
    ∀ e ∈ edges, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, used n e / (n : ℝ) ≤ cap e + ε

variable {sessions : List I} {edges : List E} {ends : E → V × V} {src dst : I → V}
  {price : E → ℝ} {bits err rate : I → ℝ} {used cap : E → ℝ}

theorem metric (conn : LP.Connected edges ends) (hp : nonneg edges price) :
    Protection.Metric (dist edges ends price) :=
  ⟨dist_nonneg ends hp, dist_self ends hp, dist_symm conn hp,
   fun x y z => dist_triangle conn hp x z y⟩

theorem bill_eq (xs : List I) (w f : I → ℝ) :
    bill xs w f = (xs.map fun i => w i * f i).sum := by
  induction xs <;> simp [bill, *]

theorem bill_le (xs : List I) (w f g : I → ℝ) (hw : nonneg xs w)
    (h : ∀ i ∈ xs, f i ≤ g i) : bill xs w f ≤ bill xs w g := by
  rw [bill_eq,bill_eq]
  exact List.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem bill_load (nd : edges.Nodup) (price : E → ℝ) (es : List (Event E V A))
    (valid : ∀ m ∈ es, m.1 ∈ edges) :
    bill edges price (load es) = (es.map (fun m => price m.1 * m.2.cost)).sum := by
  induction es with
  | nil =>
    rw [bill_eq]
    simp [load]
  | cons m ms ih =>
    have he := valid m List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
    simp only [bill_eq, load, List.map_cons, List.sum_cons, mul_add,List.sum_map_add]
    congr 1
    have pick : ∀ xs : List E, xs.Nodup →
        (xs.map (fun e => price e * (if m.1 = e then m.2.cost else 0))).sum =
          if m.1 ∈ xs then price m.1 * m.2.cost else 0 := by
      intro xs h
      induction xs with
      | nil => simp
      | cons e xs ih =>
        obtain ⟨out,nodup⟩ := List.nodup_cons.mp h
        rw [List.map_cons, List.sum_cons, ih nodup]
        by_cases eq : m.1 = e
        · subst e
          simp [out]
        · simp [eq]
    rw [pick _ nd,if_pos he]

theorem cost_le (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (hp : nonneg edges price) (es : List (Event E V A))
    (valid : ∀ m ∈ es, Legal edges ends m) :
    ((es.map Prod.snd).map (charge (dist edges ends price))).sum ≤ bill edges price (load es) := by
  rw [List.map_map, bill_load nd price es (fun m h => (valid m h).1)]
  apply List.sum_le_sum
  intro m hm
  obtain ⟨he,hop,pos⟩ := valid m hm
  apply mul_le_mul_of_nonneg_right _ pos
  have a := dist_edge_le ends nd hp he
  rcases hop with h | h
  · rw [h] at a; exact a
  · rw [dist_symm conn hp]; rw [h] at a; exact a

theorem block_price (conn : LP.Connected edges ends) (nd : edges.Nodup)
    (hp : nonneg edges price)
    (b : PriceBound (edgeGraph edges ends) (dist edges ends price))
    (run : Block sessions edges ends src dst bits err used) :
    bill sessions (fun i => dist edges ends price (src i) (dst i))
      (fun i => (1 - err i) * bits i - 1) ≤ bill edges price used := by
  obtain ⟨A,es,valid,protocol,within⟩ := run
  rw [bill_eq]
  exact (b protocol).trans
    ((cost_le conn nd hp es valid).trans (bill_le edges price _ _ hp within))

end K33e.Cost
