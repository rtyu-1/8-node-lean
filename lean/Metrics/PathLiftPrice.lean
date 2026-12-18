import Metrics.PacketProtocol
import Metrics.Normalize
import Metrics.PathLift
import Metrics.PathLiftCone

/-! Lift a certificate bound to the original network. Each original
event incurs its symbol entropy. The session legs and the relay paths
are installed before normalization, so the certificate only uses the
retained edges and maximal pairs of the representative. -/

noncomputable section
namespace PaperTools.Net
open NCC41

def NormalBound (m : Metric) : Prop :=
  ∀ (H : Rank) (s p : Tape), Code H s p → Fresh H s p →
    On (Metric.Link m.demands) s → On (Metric.Link m.edges) p →
    cost H (fun u v => (m.dist u v : ℝ)) s ≤ cost H (fun u v => (m.dist u v : ℝ)) p

/-- Pass from the pointwise local execution to its tape representation.
The price ledger uses reverse time order, while causality uses forward
time order. Reversing the summands does not change their sum. -/
theorem PriceOK.of_code {S : Finset ℕ} {d : ℕ → ℕ → ℝ}
    (h : ∀ (H : Rank) (s p : Tape), Code H s p →
      On (fun u v => u ∈ S ∧ v ∈ S) s → On (fun u v => u ∈ S ∧ v ∈ S) p →
      cost H d s ≤ cost H d p) : PriceOK S d := by
  intro g Ω inst μ v loc run
  have hs : On (fun u v => u ∈ S ∧ v ∈ S) (sources g) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact loc.ids i hi
  have hp : On (fun u v => u ∈ S ∧ v ∈ S) (wire g) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact loc.arcs _ (g.used t (List.mem_range.mp ht))
  have costed := h _ _ _ (source_code run) hs hp
  simpa only [cost,sources,wire,List.map_map,Function.comp_def,input,event,
    Diagram.events,Diagram.earlier,List.map_reverse,List.sum_reverse] using costed

theorem NormalBound.price {m : Metric} (h : NormalBound m)
    (valid : m.Valid) (pos : m.Positive) (n : 2 ≤ m.n) :
    PriceOK (Finset.range m.n) (fun u v => (m.dist u v : ℝ)) := by
  apply PriceOK.of_code
  intro H s p run hs hp
  simp only [On,Finset.mem_range] at hs hp
  refine PathLift.reduce valid pos n run hs hp ?_
  intro s' p' code demands edges
  obtain ⟨H',s'',p'',norm,fresh,onE,onD,eq,le⟩ :=
    code.normalize (d := fun u v => (m.dist u v : ℝ)) edges demands
      (fun _ _ _ => Nat.cast_nonneg _)
  rw [← eq]
  exact (h H' s'' p'' norm fresh onD onE).trans le

end PaperTools.Net
