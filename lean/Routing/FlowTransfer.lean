import Routing.Flow
import Metrics.MergerBase
import Simulation.TransmissionCost

/-!
# From prices on the coding sites to routing on the physical network

Each logical send is one commodity in a simultaneous forwarding plan.
Only the endpoints of the logical sends may encode. The physical network
may have arbitrary many additional vertices and parallel edges. We even
allow the forwarding plan to split a send fractionally across routes.
The flow on each edge pays the logarithm of the transmitted alphabet.
-/

noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow
open Merger Pairing

variable {V E : Type} [Fintype V] [Fintype E]

/-- The finite inequality needed on the coding sites, in bits. -/
def Estimate (S : Finset ℕ) : Prop :=
  ∀ (g : Diagram) (Ω : Type) [Fintype Ω] (μ : Law Ω) (v : ℕ → Ω → ℕ),
    Located g S → Executes g μ v → ∀ d, Semi S d →
    (g.ids.map fun i => d (g.src i) (g.dst i) * ent μ v (g.value i)).sum ≤
    (g.events.map fun t =>
      d (g.sender (g.dir t)) (g.receiver (g.dir t)) * ent μ v (g.payload t)).sum

/-- Coding labels map into the physical network injectively, and all
terminal pairs are among those labels. -/
structure Placement (S : Finset ℕ) (φ : ℕ → V) (base : Diagram) : Prop where
  distinct : Set.InjOn φ (S : Set ℕ)
  terminals : ∀ i ∈ base.ids, base.src i ∈ S ∧ base.dst i ∈ S

def Routed (φ : ℕ → V) (base : Diagram) (a b : E → V) (r : ℕ → ℝ) (c : E → ℝ) : Prop :=
  Routes (fun i : base.ids.toFinset => φ (base.src i)) (fun i => φ (base.dst i)) a b
    (fun i => r i) c

/-- The price of each logical send is charged on the physical edges
carrying it. A single budget covers both orientations. -/
def Forwarded (φ : ℕ → V) (g : Diagram) (a b : E → V) (c : E → ℝ)
    (N : ℕ) (A : ℕ → Type) [∀ t, Fintype (A t)] : Prop :=
  Routes (fun t : g.events.toFinset => φ (g.sender (g.dir t)))
    (fun t => φ (g.receiver (g.dir t))) a b (fun t => sendCost A t) (fun e => N * c e)

/-- A uniform input alphabet is allowed to depend on the session and
block length. The protocol separately guarantees independence. -/
def UniformMessages {Ω : Type} [Fintype Ω] (g : Diagram) (μ : Law Ω)
    (v : ℕ → Ω → ℕ) : Prop :=
  ∀ i ∈ g.ids, ∃ n : ℕ, 0 < n ∧ ∀ x, mass μ (agree v (g.value i)) x = (n : ℝ)⁻¹

/-- Operational closure allowing fresh schedules, alphabets, forwarding
plans and block lengths for every strictly positive rate tolerance. -/
def Coded (S : Finset ℕ) (φ : ℕ → V) (base : Diagram) (a b : E → V)
    (r : ℕ → ℝ) (c : E → ℝ) : Prop :=
  Placement S φ base ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (g : Diagram) (Ω : Type) (inst : Fintype Ω) (μ : @Law Ω inst)
      (v : ℕ → Ω → ℕ) (N : ℕ) (A : ℕ → Type) (size : ∀ t, Fintype (A t))
      (encode : ∀ t, Ω → A t),
    g.ids = base.ids ∧ g.src = base.src ∧ g.dst = base.dst ∧
    Located g S ∧ @Executes Ω inst g μ v ∧ @UniformMessages Ω inst g μ v ∧ 0 < N ∧
    (∀ t < g.length, ∀ x y, encode t x = encode t y → agree v (g.payload t) x y) ∧
    @Forwarded V E _ φ g a b c N A size ∧
    ∀ i ∈ g.ids, (N : ℝ) * (r i - δ) ≤ @ent Ω inst μ v (g.value i)

variable {S : Finset ℕ} {φ : ℕ → V} {base g : Diagram} {a b : E → V}
    {r : ℕ → ℝ} {c : E → ℝ}

omit [Fintype V] in
theorem Price.pull {d : V → V → ℝ} (hd : Price d) (φ : ℕ → V) (S : Finset ℕ) :
    Semi S (fun u v => d (φ u) (φ v)) where
  nonneg _ _ _ _ := hd.nonneg _ _
  diag _ _ := hd.diag _
  symm _ _ _ _ := hd.symm _ _
  triangle _ _ _ _ _ _ := hd.triangle _ _ _

theorem list_sum (l : List ℕ) (h : l.Nodup) (f : ℕ → ℝ) :
    (∑ i : l.toFinset, f i) = (l.map f).sum :=
  (sum_subtype l.toFinset (fun _ => Iff.rfl) f).symm.trans (List.sum_toFinset f h)

theorem events_nodup (g : Diagram) : g.events.Nodup := by
  exact List.nodup_reverse.mpr List.nodup_range

theorem Routed.bound (routed : Routed φ base a b r c) (d : V → V → ℝ) (hd : Price d) :
    (base.ids.map fun i => d (φ (base.src i)) (φ (base.dst i)) * r i).sum ≤
      ∑ e, d (a e) (b e) * c e := by
  rw [← list_sum base.ids base.ids_unique]
  exact Routes.bound routed d hd

theorem routed (hr : ∀ i ∈ base.ids, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e)
    (h : ∀ d, Price d →
      (base.ids.map fun i => d (φ (base.src i)) (φ (base.dst i)) * r i).sum ≤
        ∑ e, d (a e) (b e) * c e) : Routed φ base a b r c := by
  unfold Routed
  apply route (I := ↥base.ids.toFinset) _ _ _ _ _ _ (fun i => hr i (List.mem_toFinset.mp i.property)) hc
  intro d hd
  specialize h d hd
  rw [← list_sum _ base.ids_unique] at h
  exact h

theorem forward_iff {N : ℕ} {A : ℕ → Type} [∀ t, Fintype (A t)] (hc : ∀ e, 0 ≤ c e)
    (nn : ∀ t ∈ g.events, 0 ≤ sendCost A t) :
    Forwarded φ g a b c N A ↔ ∀ d, Price d →
      (g.events.map fun t =>
        d (φ (g.sender (g.dir t))) (φ (g.receiver (g.dir t))) * sendCost A t).sum ≤
      ∑ e, d (a e) (b e) * (N * c e) := by
  unfold Forwarded
  rw [route_iff (I := ↥g.events.toFinset) _ _ _ _ _ _ (fun i => nn i (List.mem_toFinset.mp i.property))
    (fun e => mul_nonneg (Nat.cast_nonneg _) (hc e))]
  simp only [← list_sum _ (events_nodup g)]

private theorem sum_mono {l : List ℕ} (nd : l.Nodup) {f h : ℕ → ℝ}
    (le : ∀ i ∈ l, f i ≤ h i) : (l.map f).sum ≤ (l.map h).sum := by
  rw [← List.sum_toFinset f nd,← List.sum_toFinset h nd]
  exact sum_le_sum fun _ hi => le _ (List.mem_toFinset.mp hi)

/-- A single finite block. There is no error or limiting term in this
comparison, and no requirement of a uniform distribution on the inputs. -/
theorem block_bound {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}
    {N : ℕ} {A : ℕ → Type} [∀ t, Fintype (A t)]
    (est : Estimate S) (loc : Located g S) (run : Executes g μ v)
    (encode : ∀ t, Ω → A t)
    (enc : ∀ t < g.length, ∀ x y, encode t x = encode t y → agree v (g.payload t) x y)
    (fit : Forwarded φ g a b c N A) (d : V → V → ℝ) (hd : Price d) :
    (g.ids.map fun i => d (φ (g.src i)) (φ (g.dst i)) * ent μ v (g.value i)).sum ≤
      (N : ℝ) * ∑ e, d (a e) (b e) * c e := by
  have cap := Routes.bound fit d hd
  rw [mul_sum]
  refine le_trans (est g Ω μ v loc run _ (hd.pull φ S)) ?_
  refine le_trans ?_ (cap.trans_eq (sum_congr rfl fun e _ => mul_left_comm _ _ _))
  rw [list_sum g.events (events_nodup g)
    (fun t => d (φ (g.sender (g.dir t))) (φ (g.receiver (g.dir t))) * sendCost A t)]
  apply sum_mono (events_nodup g)
  intro t ht
  have hlt : t < g.length := List.mem_range.mp (List.mem_reverse.mp ht)
  exact mul_le_mul_of_nonneg_left (H_le_card μ (agree_equiv v _) (encode t)
    (enc t hlt)) (hd.nonneg _ _)

/-- Pass to the closure with the same finite price vector throughout.
The number of forwarding vertices is unrestricted. -/
theorem transfer (est : Estimate S) (hr : ∀ i ∈ base.ids, 0 ≤ r i)
    (hc : ∀ e, 0 ≤ c e) (h : Coded S φ base a b r c) : Routed φ base a b r c := by
  apply routed hr hc
  intro d hd
  let w := fun i => d (φ (base.src i)) (φ (base.dst i))
  let D := (base.ids.map fun i => w i * r i).sum
  let B := (base.ids.map w).sum
  let C := ∑ e, d (a e) (b e) * c e
  have close (δ : ℝ) (hδ : 0 < δ) : D - B * δ ≤ C := by
    obtain ⟨g,Ω,inst,μ,v,N,A,size,f,ids,src,dst,loc,run,_,n,enc,fit,near⟩ := h.2 δ hδ
    letI : Fintype Ω := inst
    letI : ∀ t, Fintype (A t) := size
    have hN : (0 : ℝ) < N := by exact_mod_cast n
    have finite := block_bound est loc run f enc fit d hd
    rw [ids,src,dst] at finite
    rw [ids] at near
    apply le_of_mul_le_mul_left _ hN
    refine le_trans ?_ finite
    have expand : D - B * δ = (base.ids.map fun i => w i * (r i - δ)).sum := by
      unfold D B
      simp only [mul_sub,← List.sum_map_mul_right]
      rw [← List.sum_toFinset _ base.ids_unique, ← List.sum_toFinset _ base.ids_unique,
        ← List.sum_toFinset _ base.ids_unique, sum_sub_distrib]
    rw [expand,← List.sum_map_mul_left]
    apply sum_mono base.ids_unique
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (near i hi) (hd.nonneg _ _)
  have hB : 0 ≤ B := List.sum_nonneg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hd.nonneg _ _)
  change D ≤ C
  by_contra! gap
  have pos := div_pos (sub_pos.mpr gap) (add_pos_of_nonneg_of_pos hB zero_lt_one)
  linarith only [close _ pos,pos,mul_div_cancel₀ (D - C)
    (add_pos_of_nonneg_of_pos hB zero_lt_one).ne']

end PaperTools.Flow
