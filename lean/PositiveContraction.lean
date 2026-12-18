import Contraction.ExactContraction

/-!
# The contraction bound with error removal only at fixed positive capacities

Each direction across the partition labels one undirected link. For any
positive slack ε, all sufficiently long simulations use at most the
same fixed budget on each link, namely its total target rate plus ε.
The error-removal hypothesis is applied at these strictly positive
capacities. Only a scalar cost inequality is passed to the limit.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Positive
open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing Feedback
open NCC41.Paper.Constructive (Data)
open Net (PhysicalLower FiniteLower physical_closure)

/-- An ordinary finite machine with a fixed link budget. The tolerance
d applies only to the message rates. All wire letters sent on the same
link are charged together, including repeated uses of that link. -/
def FixedBlock (g : Diagram) (a : Child ℝ) (r c : ℕ → ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (D : ℕ → Finset A) (h : ∀ i, (D i).Nonempty)
    (v₀ : ℕ → A) (wires : ℕ → ℕ) (M : Machine A g a wires),
    (∀ i ∈ g.ids, (n:ℝ) * (r i - d) ≤ Real.log (D i).card / Real.log 2) ∧
    (∀ t < g.length, g.dir t ∈ a.dirs → 0 < wires t) ∧
    (∀ j ∈ a.dirs, totalRate g (fun t => Real.log (wires t) / Real.log 2) j ≤ (n:ℝ) * c j) ∧
    average (fun i => Feedback.uniform (D i) (h i)) (error M.correct) g.ids v₀ ≤ e

/-- Unpriced error removal at a fixed strictly positive capacity vector.
Independent messages are uniform. The premise controls their joint
average decoding error. The conclusion is the zero-error rate closure
at the very same capacities. Neither a cost comparison nor an inclusion
between the regions for different capacity vectors is assumed. -/
def LangbergEffros : Prop :=
  ∀ (V : Type) [Fintype V] (S : Finset ℕ) (φ : ℕ → V)
    (g : Diagram) (a : Child ℝ) (r c : ℕ → ℝ),
    Set.InjOn φ (S : Set ℕ) → Geometry g a →
    (∀ i ∈ g.ids, source g a i ∈ S ∧ sink g a i ∈ S) →
    (∀ j ∈ a.dirs, orig g a j ∈ S ∧ dest g a j ∈ S) →
    (∀ i ∈ g.ids, 0 ≤ r i) → (∀ j ∈ a.dirs, 0 < c j) →
    (∀ d e : ℝ, 0 < d → 0 < e → ∀ᶠ n : ℕ in Filter.atTop,
      FixedBlock g a r c n d e) →
    Flow.Physical.Achievable S φ {g with src := source g a, dst := sink g a}
      (fun j : a.dirs.toFinset => φ (orig g a j)) (fun j => φ (dest g a j)) r
      (fun j => c j)

private theorem count (dir : ℕ → ℕ) (j : ℕ) (ts : List ℕ) :
    (Data.directions dir j ts).length ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    rw [Data.directions]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

private theorem accumulate (ts : List ℕ) (rates cost : ℕ → ℝ) (n δ : ℝ)
    (charge : ∀ t ∈ ts, cost t ≤ n * (rates t + δ)) :
    (ts.map cost).sum ≤ n * ((ts.map rates).sum + ts.length * δ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have tail := ih (fun j hj => charge j (List.mem_cons_of_mem _ hj))
    apply (add_le_add (charge t List.mem_cons_self) tail).trans_eq
    ring

variable {g base : Diagram} {a : Child ℝ} {r rates : ℕ → ℝ}

/-- A common tolerance per event works for every link simultaneously.
The positive denominator also covers schedules with no transmissions. -/
theorem link_budget {wires : ℕ → ℕ} {n : ℕ} {δ ε : ℝ} (nonneg : 0 ≤ δ)
    (small : δ ≤ ε / ((g.events.length : ℝ) + 1))
    (load : permittedLoad g a rates n δ wires) (j : ℕ) (hj : j ∈ a.dirs) :
    totalRate g (fun t => Real.log (wires t) / Real.log 2) j ≤
      (n:ℝ) * (totalRate g rates j + ε) := by
  let ts := Data.directions g.dir j g.events
  have length : (ts.length : ℝ) ≤ (g.events.length : ℝ) := by
    exact_mod_cast count g.dir j g.events
  have slack : (ts.length : ℝ) * δ ≤ ε := by
    have pos := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℝ) g.events.length) zero_lt_one
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (length.trans (le_add_of_nonneg_right zero_le_one))
      nonneg).trans ((le_div_iff₀ pos).mp small)
  refine (accumulate ts rates (fun t => Real.log (wires t) / Real.log 2) n δ ?_).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl slack) (Nat.cast_nonneg _))
  intro t ht
  obtain ⟨lt,eq⟩ := NoiseBudget.mem_directions ht
  exact (load t lt (by rw [eq]; exact hj)).2

/-- The approximation family gives codes for every prescribed positive
inflation. The edge budgets are now independent of the accuracy and
error tolerances of the codes. -/
theorem fixed_blocks
    (blocks : ∀ δ e : ℝ, 0 < δ → 0 < e → ∀ᶠ n : ℕ in Filter.atTop,
      ExecutableBlock g a r rates n δ e)
    {ε : ℝ} (pos : 0 < ε) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop,
      FixedBlock g a r (fun j => totalRate g rates j + ε) n d e := by
  let δ := min d (ε / ((g.events.length : ℝ) + 1))
  have hδ : 0 < δ := lt_min hd
    (div_pos pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  apply (blocks δ e hδ he).mono
  intro n block
  obtain ⟨A,fin,D,h,v,wires,M,near,load,err⟩ := block
  refine ⟨A,fin,D,h,v,wires,M,?_,fun t ht ht' => (load t ht ht').1,
    link_budget hδ.le (min_le_right _ _) load,err⟩
  intro i hi
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left d _) (r i))
    (Nat.cast_nonneg n)).trans (near i hi)

private theorem expand (es : List ℕ) (p c : ℕ → ℝ) (ε : ℝ) :
    bill es p (fun j => c j + ε) = bill es p c + (es.map p).sum * ε := by
  induction es with
  | nil => simp [bill]
  | cons j es ih =>
    change p j * (c j + ε) + bill es p (fun i => c i + ε) =
      (p j * c j + bill es p c) + (p j + (es.map p).sum) * ε
    rw [ih]
    ring

/-- The only limit in capacity slack is taken in a finite weighted sum. -/
theorem price_limit {R : ℝ} {es : List ℕ} {p c : ℕ → ℝ}
    (prices : ∀ j ∈ es, 0 ≤ p j)
    (bound : ∀ ε : ℝ, 0 < ε → R ≤ bill es p (fun j => c j + ε)) :
    R ≤ bill es p c := by
  let P := (es.map p).sum
  have hP : 0 ≤ P := List.sum_nonneg (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact prices j hj)
  by_contra! gap
  have pos := add_pos_of_nonneg_of_pos hP zero_lt_one
  have small := div_pos (sub_pos.mpr gap) pos
  have fact := bound _ small
  rw [expand] at fact
  change R ≤ bill es p c + P * _ at fact
  linarith only [small,fact,mul_div_cancel₀ (R - bill es p c) pos.ne']

private theorem total_nonneg
    (nn : ∀ t < g.length, g.dir t ∈ a.dirs → 0 ≤ rates t) (j : ℕ) (hj : j ∈ a.dirs) :
    0 ≤ totalRate g rates j := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨lt,eq⟩ := NoiseBudget.mem_directions ht
  exact nn t lt (by rw [eq]; exact hj)

/-- A price bound known on every strictly positive capacity vector
of this fixed graph bounds every family of executable simulations.
The supporting set S may be empty. A coding label in S maps to itself. -/
theorem price_of_fixed {S : Finset ℕ} (leq : LangbergEffros)
    (geo : Geometry g a) (prices : ∀ j ∈ a.dirs, 0 ≤ a.price j)
    (msg : ∀ i ∈ g.ids, source g a i ∈ S ∧ sink g a i ∈ S)
    (edge : ∀ j ∈ a.dirs, orig g a j ∈ S ∧ dest g a j ∈ S)
    (hr : ∀ i ∈ g.ids, 0 ≤ r i)
    (ht : ∀ t < g.length, g.dir t ∈ a.dirs → 0 ≤ rates t)
    (blocks : ∀ δ e : ℝ, 0 < δ → 0 < e → ∀ᶠ n : ℕ in Filter.atTop,
      ExecutableBlock g a r rates n δ e)
    (fixed_bound : ∀ (φ : ℕ → S), (∀ u ∈ S, (φ u).val = u) →
      ∀ c : ℕ → ℝ, (∀ j ∈ a.dirs, 0 < c j) →
      Flow.Physical.Achievable S φ {g with src := source g a, dst := sink g a}
        (fun j : a.dirs.toFinset => φ (orig g a j)) (fun j => φ (dest g a j)) r
        (fun j => c j) →
      bill g.ids a.coeff r ≤ bill a.dirs a.price c) :
    bill g.ids a.coeff r ≤ bill a.dirs a.price (totalRate g rates) := by
  by_cases occupied : S.Nonempty
  · obtain ⟨x,hx⟩ := occupied
    let φ : ℕ → S := fun u => if h : u ∈ S then ⟨u,h⟩ else ⟨x,hx⟩
    have fixed (u : ℕ) (hu : u ∈ S) : (φ u).val = u := by simp [φ,hu]
    have inject : Set.InjOn φ (S : Set ℕ) := by
      intro i hi j hj eq
      exact (fixed i hi).symm.trans ((congrArg Subtype.val eq).trans (fixed j hj))
    apply price_limit prices
    intro ε hε
    have positive (j : ℕ) (hj : j ∈ a.dirs) : 0 < totalRate g rates j + ε :=
      add_pos_of_nonneg_of_pos (total_nonneg ht j hj) hε
    exact fixed_bound φ fixed _ positive (leq S S φ g a r (fun j => totalRate g rates j + ε)
      inject geo msg edge hr positive (fixed_blocks blocks hε))
  · have hi : g.ids = [] := List.eq_nil_iff_forall_not_mem.mpr
      fun i h => occupied ⟨_,(msg i h).1⟩
    have he : a.dirs = [] := List.eq_nil_iff_forall_not_mem.mpr
      fun j h => occupied ⟨_,(edge j h).1⟩
    simp [bill,hi,he]

/-- First close rates at each fixed positive capacity vector, then
let the capacity slack decrease to zero in the price inequality. -/
theorem physical_upgrade (leq : LangbergEffros) (geo : Geometry base a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) (coeff : ∀ i ∈ base.ids, 0 ≤ a.coeff i)
    (lower : PhysicalLower base a) : ExecutableLower base a := by
  intro g same r rates hr ht blocks
  have geo' : Geometry g a := {
    unique := geo.unique
    directions := by simpa only [same.arcs,same.sender,same.receiver] using geo.directions
    boundary := by simpa only [same.sender,same.receiver] using geo.boundary
    source := by simpa only [same.ids,same.sender,same.src] using geo.source }
  have lower' : PhysicalLower g a := by
    have src : source g a = source base a := by funext i; simp only [source,same.src]
    have dst : sink g a = sink base a := by funext i; simp only [sink,same.dst]
    simpa only [PhysicalLower,FiniteLower,src,dst,orig,dest,same.ids,same.sender,same.receiver] using lower
  let S := (g.ids.toFinset.image (source g a) ∪ g.ids.toFinset.image (sink g a) ∪
    a.dirs.toFinset.image (orig g a) ∪ a.dirs.toFinset.image (dest g a))
  have msg (i : ℕ) (hi : i ∈ g.ids) : source g a i ∈ S ∧ sink g a i ∈ S := by
    simp only [S, Finset.mem_union]
    exact ⟨.inl (.inl (.inl (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi)))),
      .inl (.inl (.inr (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi))))⟩
  have edge (e : ℕ) (he : e ∈ a.dirs) : orig g a e ∈ S ∧ dest g a e ∈ S := by
    simp only [S, Finset.mem_union]
    exact ⟨.inl (.inr (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))),
      .inr (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))⟩
  apply price_of_fixed leq geo' prices msg edge hr ht blocks
  intro φ fixed c _ code
  exact physical_closure geo' prices (by rw [same.ids]; exact coeff) lower' edge fixed code

variable {op : Op} {edges : List (Link ℝ)} {ops : List Op}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

open ZeroError (Valid)

/-- Keep the finite zero-error premises of Theorem 11. -/
theorem operational (leq : LangbergEffros) (h : Valid g op) :
    Operational.ValidOp g op := by
  cases op with
  | separate => exact h
  | contract w a K L =>
    exact ⟨h.1, h.2.1, .inl (physical_upgrade leq h.2.1 h.1.2.1 h.1.2.2.1 h.2.2)⟩

#print axioms link_budget
#print axioms fixed_blocks
#print axioms price_limit
#print axioms price_of_fixed
#print axioms physical_upgrade
#print axioms operational

/-- Theorem 11, finite protocol form with joint entropy in both directions. -/
theorem contraction_entropy (leq : LangbergEffros)
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Valid g op)
    (matrix : Matching (frame g) edges ops)
    (protocol : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum :=
  Operational.contraction_entropy network (fun i hi => operational leq (opsOK i hi))
    matrix protocol

/-- Theorem 11, rate form. The same matching works for all approximations. -/
theorem contraction_capacity (leq : LangbergEffros)
    {c : Link ℝ → ℝ} {r : ℕ → ℝ}
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Valid g op)
    (matrix : Matching (frame g) edges ops)
    (nonneg : ∀ i ∈ g.ids, 0 ≤ r i)
    (rates : network.Rates c r) :
    bill g.ids (beta ops) r ≤ (edges.map fun e => e.price * c e).sum :=
  Operational.contraction_capacity network (fun i hi => operational leq (opsOK i hi))
    matrix nonneg rates

/-- Finite independent random seeds may be fixed before applying the bound. -/
theorem contraction_randomized (leq : LangbergEffros) {Θ : Type} [Fintype Θ]
    (ν : Law Θ) (μ : Law Ω)
    (network : UndirectedLayout g edges)
    (opsOK : ∀ op ∈ ops, Valid g op)
    (matrix : Matching (frame g) edges ops)
    (s : Θ → ℕ → Ω → ℕ)
    (run : ∀ θ, Executes g μ (s θ))
    (fixed : ∀ i ∈ g.ids, ∀ θ φ x, agree (mixed s) (g.value i) (θ,x) (φ,x)) :
    bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed s) (g.value i)) ≤
      (edges.map fun e => e.price * ent (ν.prod μ) (mixed s)
        (join (g.tape [network.forward e] g.events)
              (g.tape [network.backward e] g.events))).sum :=
  Operational.contraction_randomized ν μ network
    (fun i hi => operational leq (opsOK i hi)) matrix s run fixed

#print axioms contraction_entropy
#print axioms contraction_capacity
#print axioms contraction_randomized

end PaperTools.Positive
