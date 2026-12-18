import Routing.PhysicalDirect
import Routing.CapacityInput
import Metrics.PathLiftPrice
import Metrics.HopReal
import Metrics.Merger

/-!
# Applying the finite catalogues to arbitrary physical networks

A certified representative can call the capacity result at the previous
order only. Merge uses both smaller networks. The two-hop and entropy cases
instead apply their estimates on the reduced tapes. A classified list of
certified representatives therefore advances the number of coding sites
by one, regardless of the number of forwarding vertices.
-/

noncomputable section
namespace PaperTools.Net
open Merger

def Certified (m : NCC41.Metric) : Prop :=
  Merger.Small (m.n - 1) → PriceOK (Finset.range m.n) (fun u v => (m.dist u v : ℝ))

private theorem semi {m : NCC41.Metric} (valid : m.Valid) :
    Semi (Finset.range m.n) (fun u v => (m.dist u v : ℝ)) where
  nonneg _ _ _ _ := Nat.cast_nonneg _
  diag x hx := by rw [valid.diag x (Finset.mem_range.mp hx),Nat.cast_zero]
  symm x hx y hy := congrArg Nat.cast (valid.symm x (Finset.mem_range.mp hx) y
    (Finset.mem_range.mp hy))
  triangle x hx y hy z hz := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (valid.triangle x (Finset.mem_range.mp hx)
      y (Finset.mem_range.mp hy) z (Finset.mem_range.mp hz))

theorem certified_merge {m : NCC41.Metric} (valid : m.Valid) (many : 4 ≤ m.n)
    (merge : m.Mergeable) : Certified m := by
  obtain ⟨u,v,uv,vn,same⟩ := merge
  intro small g Ω inst μ x loc run
  exact Merger.merge run loc (semi valid) (Finset.mem_range.mpr (uv.trans vn))
    (Finset.mem_range.mpr vn) uv.ne
    (fun w hw left right => congrArg Nat.cast
      (same w (Finset.mem_range.mp hw) left right))
    (by rwa [Finset.card_range]) (by rwa [Finset.card_range])

theorem certified_entropy {m : NCC41.Metric} (valid : m.Valid) (many : 4 ≤ m.n)
    (non : ¬m.Mergeable) (h : NormalBound m) : Certified m :=
  fun _ => h.price valid (valid.positive non) (by omega)

theorem certified_hop {m : NCC41.Metric} (valid : m.Valid) (many : 4 ≤ m.n)
    (non : ¬m.Mergeable) (two : m.TwoHop) : Certified m :=
  certified_entropy valid many non
    (fun _ _ _ run _ demands edges => run.hop_cost valid two demands edges)

def Done (n : ℕ) (ms : List NCC41.Metric) : Prop :=
  ∀ m ∈ ms, m.n = n ∧ Certified m

namespace Done
variable {n : ℕ} {m : NCC41.Metric} {xs ys : List NCC41.Metric}

theorem singleton (order : m.n = n) (ok : Certified m) : Done n [m] := by
  intro x hx
  rw [List.mem_singleton] at hx
  exact hx.symm ▸ And.intro order ok

theorem append (x : Done n xs) (y : Done n ys) : Done n (xs ++ ys) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (x m) (y m)

theorem prices (cert : Done (n + 1) xs) (prev : Merger.Small n) :
    ∀ x ∈ xs, PriceOK (Finset.range (n+1)) (fun u v => (x.dist u v : ℝ)) := by
  intro x hx
  obtain ⟨order,ok⟩ := cert x hx
  have pre : Merger.Small (x.n - 1) := by rw [order]; exact prev
  rw [← order]
  exact ok pre

end Done

end PaperTools.Net
