import Metrics.MergerBase
import Foundations.Metric

/-! Reduction of a real semimetric to a finite list of integral rays.
The external classification is purely geometric. All operations on the
protocol, including the label change on every scheduled send, are proved
here. Both price sums count each occurrence, including repeated endpoints. -/

noncomputable section
namespace PaperTools.Net
open Merger

def PriceOK (S : Finset ℕ) (d : ℕ → ℕ → ℝ) : Prop :=
  ∀ (g : Diagram) (Ω : Type) [Fintype Ω] (μ : Law Ω) (v : ℕ → Ω → ℕ),
    Located g S → Executes g μ v →
    (g.ids.map fun i => d (g.src i) (g.dst i) * ent μ v (g.value i)).sum ≤
    (g.events.map fun t =>
      d (g.sender (g.dir t)) (g.receiver (g.dir t)) * ent μ v (g.payload t)).sum

namespace PriceOK
variable {S T : Finset ℕ} {d q : ℕ → ℕ → ℝ} {g : Diagram}

def mapSites (g : Diagram) (f : ℕ → ℕ) : Diagram :=
  {g with
    src := f ∘ g.src
    dst := f ∘ g.dst
    sender := f ∘ g.sender, receiver := f ∘ g.receiver}

/-- A site can ignore extra inputs and history. Even identifying sites
preserves this implication. -/
theorem simulate {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}
    (run : Executes g μ v) (f : ℕ → ℕ) : Executes (mapSites g f) μ v where
  independent := run.independent
  send t ht a b inputs past :=
    run.send t ht a b (fun i hi h => inputs i hi (congrArg f h))
      (fun j hj h => past j hj (congrArg f h))
  decode i hi a b inputs past :=
    run.decode i hi a b (fun k hk h => inputs k hk (congrArg f h))
      (fun j hj h => past j hj (congrArg f h))

theorem pull (h : PriceOK T d) (f : ℕ → ℕ) (hf : ∀ u ∈ S, f u ∈ T) :
    PriceOK S (fun u v => d (f u) (f v)) := by
  intro g Ω inst μ v loc run
  have hm : Located (mapSites g f) T :=
    ⟨fun i hi => ⟨hf _ (loc.ids i hi).1,hf _ (loc.ids i hi).2⟩,
     fun e he => ⟨hf _ (loc.arcs e he).1,hf _ (loc.arcs e he).2⟩⟩
  exact h _ Ω μ v hm (simulate run f)

theorem congr_on (h : PriceOK S d) (eq : ∀ u ∈ S, ∀ v ∈ S, q u v = d u v) :
    PriceOK S q := by
  intro g Ω inst μ v loc run
  have e₁ : (g.ids.map fun i => q (g.src i) (g.dst i) * ent μ v (g.value i)) =
      (g.ids.map fun i => d (g.src i) (g.dst i) * ent μ v (g.value i)) := by
    apply List.map_congr_left
    intro i hi
    rw [eq _ (loc.ids i hi).1 _ (loc.ids i hi).2]
  have e₂ : (g.events.map fun t =>
        q (g.sender (g.dir t)) (g.receiver (g.dir t)) * ent μ v (g.payload t)) =
      (g.events.map fun t =>
        d (g.sender (g.dir t)) (g.receiver (g.dir t)) * ent μ v (g.payload t)) := by
    apply List.map_congr_left
    intro t ht
    have ha := loc.arcs _ (g.used t (List.mem_range.mp (List.mem_reverse.mp ht)))
    rw [eq _ ha.1 _ ha.2]
  rw [e₁,e₂]
  exact h g Ω μ v loc run

private theorem sum_zero (l : List ℕ) (x : ℕ → ℝ) :
    (l.map fun i => (0 : ℝ) * x i).sum = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,ih,zero_mul,zero_add]

theorem zero (S : Finset ℕ) : PriceOK S (fun _ _ => 0) := by
  intro g Ω inst μ v _ _
  rw [sum_zero,sum_zero]

private theorem weighted_sum (l : List ℕ) (r : ℝ) (a b x : ℕ → ℝ) :
    (l.map fun i => (r * a i + b i) * x i).sum =
      r * (l.map fun i => a i * x i).sum + (l.map fun i => b i * x i).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem combine (h : PriceOK S d) (k : PriceOK S q) {r : ℝ} (hr : 0 ≤ r) :
    PriceOK S (fun u v => r * d u v + q u v) := by
  intro g Ω inst μ v loc run
  rw [weighted_sum,weighted_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (h g Ω μ v loc run) hr)
    (k g Ω μ v loc run)

end PriceOK

/-- Each representative may occur several times, with different labelings. -/
structure ConeTerm where
  metric : NCC41.Metric
  label : ℕ → ℕ
  weight : ℝ

def ConeTerm.value (a : ConeTerm) (u v : ℕ) : ℝ :=
  a.metric.dist (a.label u) (a.label v)

def ConeTerm.Valid (S : Finset ℕ) (n : ℕ) (metrics : List NCC41.Metric)
    (a : ConeTerm) : Prop :=
  a.metric ∈ metrics ∧ a.metric.n = n ∧ 0 ≤ a.weight ∧
  (∀ u ∈ S, a.label u < n) ∧ Set.InjOn a.label (S : Set ℕ)

/-- Geometric input in the original site coordinates. No reference to
messages, capacities, certificate validity or the desired cost inequality. -/
def Classification (n : ℕ) (metrics : List NCC41.Metric) : Prop :=
  ∀ S : Finset ℕ, S.card = n → ∀ d, Semi S d →
    ∃ xs : List ConeTerm, (∀ a ∈ xs, a.Valid S n metrics) ∧
      ∀ u ∈ S, ∀ v ∈ S, d u v = (xs.map fun a => a.weight * a.value u v).sum

namespace Classification
variable {n : ℕ} {metrics : List NCC41.Metric} {S : Finset ℕ}

theorem combine
    (reps : ∀ m ∈ metrics, PriceOK (Finset.range n) (fun x y => (m.dist x y : ℝ)))
    {xs : List ConeTerm} (ok : ∀ a ∈ xs, a.Valid S n metrics) :
    PriceOK S (fun u v => (xs.map fun a => a.weight * a.value u v).sum) := by
  induction xs with
  | nil => exact PriceOK.zero S
  | cons a xs ih =>
    obtain ⟨mem,_,weight,into,_⟩ := ok a List.mem_cons_self
    have hp : PriceOK S a.value :=
      (reps _ mem).pull a.label (fun u hu => Finset.mem_range.mpr (into u hu))
    have tail := ih fun b hb => ok b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.sum_cons]
    exact hp.combine tail weight

theorem price (hc : Classification n metrics)
    (reps : ∀ m ∈ metrics, PriceOK (Finset.range n) (fun x y => (m.dist x y : ℝ)))
    {S : Finset ℕ} (hn : S.card = n) (d : ℕ → ℕ → ℝ) (hd : Semi S d) : PriceOK S d := by
  obtain ⟨xs,ok,eq⟩ := hc S hn d hd
  exact (combine reps ok).congr_on eq

end Classification
end PaperTools.Net
