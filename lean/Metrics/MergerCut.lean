import Metrics.MergerParts

/-!
# Accounting on the shared cut

For each crossing direction the sender is collapsed in one quotient and
the receiver is collapsed in the other. The half-distance is paid exactly
once. The entropy that remains on the cut after all crossing messages are
known is charged against the output of the sender's collapsed block.
-/
noncomputable section
namespace PaperTools.Merger
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {S : Finset ℕ} {g : Diagram}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

def amount (g : Diagram) (μ : Law Ω) (v : ℕ → Ω → ℕ) (e : ℕ) :=
  (((g.data μ v).symbol e).map fun t => ent μ v (g.payload t)).sum

theorem upper (run : Executes g μ v) (e : ℕ) (F : List ℕ) (K : Bits) :
    (g.data μ v).q e F K ≤ amount g μ v e := by
  unfold Data.q amount
  induction (g.data μ v).symbol e with
  | nil => exact le_rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    apply add_le_add _ ih
    have h := run.entropy.laws.diminish (g.payload t) [] ((g.data μ v).obs e t F K)
    rw [zero_join,NCC41.ZeroRecovery.cond,NCC41.ZeroRecovery.cond,
      zero_join,run.entropy.laws.zero,sub_zero] at h
    exact h

def refund (g : Diagram) (μ : Law Ω) (v : ℕ → Ω → ℕ) (b : ℕ → Bool) (e : ℕ) :=
  (g.data μ v).q e (boundary g b) off - (g.data μ v).q e (boundary g b) (splits g b)

theorem sep (run : Executes g μ v) (b : ℕ → Bool) (nd : g.arcs.Nodup)
    (src : ∀ i ∈ g.ids, ∃ e, g.sender e = g.src i) :
    bill g.ids (changeBy off (splits g b)) (g.data μ v).r =
      (g.arcs.map fun e => if b (g.sender e) != b (g.receiver e)
        then refund g μ v b e else 0).sum := by
  have h := (g.data μ v).separation run.entropy (boundary g b) off (splits g b)
    (nd.filter _) (by
      intro i hi diff
      apply (g.separated_iff μ v _ _ (src i hi)).mpr
      intro path
      apply diff
      simp [off,splits,reached path])
  rw [← Quotient.sum_filtered]
  refine (eq_sub_of_add_eq h).trans ?_
  change _ = ((boundary g b).map _).sum
  suffices ∀ l : List ℕ,
      (l.map fun e => (g.data μ v).q e (boundary g b) off).sum -
      (l.map fun e => (g.data μ v).q e (boundary g b) (splits g b)).sum =
      (l.map (refund g μ v b)).sum from this (boundary g b)
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih,refund]
    ring

namespace Quotient

/-- A block collapses exactly the vertices of the indicated colour. -/
def Collapses (q : Quotient S) (b : ℕ → Bool) (c : Bool) (root : ℕ) :=
  ∀ x, q.f x = root ↔ b x = c

variable {q : Quotient S} {b : ℕ → Bool} {c : Bool} {root : ℕ}

theorem incident_root (h : q.Collapses b c root) :
    q.incident g root = boundary g b := by
  unfold incident boundary
  apply congrArg (fun f => g.arcs.filter f)
  funext e
  simp only [h _]
  cases c <;> cases b (g.sender e) <;> cases b (g.receiver e) <;> rfl

theorem basic (q : Quotient S) (run : Executes g μ v) (loc : Located g S)
    {e : ℕ} (he : e ∈ g.arcs) :
    q.spend g μ v e ≤ q.value (g.sender e) (g.receiver e) * amount g μ v e := by
  unfold spend
  apply mul_le_mul_of_nonneg_left _ (q.nonneg (loc.arcs e he).1 (loc.arcs e he).2)
  exact (sub_le_self _ ((g.data μ v).qNonneg run.entropy _ _ _)).trans (upper run _ _ _)

theorem sender (run : Executes g μ v) (loc : Located g S) {e : ℕ} (he : e ∈ g.arcs)
    (h : q.Collapses b c root) (hs : b (g.sender e) = c) :
    q.spend g μ v e ≤ q.value (g.sender e) (g.receiver e) *
      (amount g μ v e - (g.data μ v).q e (boundary g b) (splits g b)) := by
  unfold spend
  rw [(h _).mpr hs,incident_root h]
  apply mul_le_mul_of_nonneg_left _ (q.nonneg (loc.arcs e he).1 (loc.arcs e he).2)
  apply sub_le_sub (upper run _ _ _)
  apply (g.data μ v).pairing run.entropy (fun _ he => he)
  intro i hi hk
  have hsrc : b (g.src i) = c := (reached ((g.comp_node _ _ _).mp hi)).trans hs
  have hk' := bne_iff_ne.mp hk
  apply bne_iff_ne.mpr
  intro hd
  exact hk' (((h _).mpr hsrc).trans ((h _).mpr (hd.symm.trans hsrc)).symm)

theorem receiver (run : Executes g μ v) (loc : Located g S) {e : ℕ} (he : e ∈ g.arcs)
    (h : q.Collapses b c root) (hr : b (g.receiver e) = c) :
    q.spend g μ v e ≤ q.value (g.sender e) (g.receiver e) *
      (g.data μ v).q e (boundary g b) off := by
  unfold spend
  rw [(h _).mpr hr,incident_root h]
  apply mul_le_mul_of_nonneg_left _ (q.nonneg (loc.arcs e he).1 (loc.arcs e he).2)
  exact sub_le_self _ ((g.data μ v).qNonneg run.entropy _ _ _)

end Quotient
end PaperTools.Merger
