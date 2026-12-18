import Metrics.MergerCut

/-!
# Combining the bills

The hypotheses below concern only geometry and prices. One quotient
collapses the false side, the other collapses the true side. Every pair
of vertices has its old distance plus the shared price when separated.
-/
noncomputable section
namespace PaperTools.Merger
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

structure Couple (S : Finset ℕ) (d : ℕ → ℕ → ℝ) where
  a : Quotient S
  b : Quotient S
  side : ℕ → Bool
  h : ℝ
  nonneg : 0 ≤ h
  rootA : ℕ
  rootB : ℕ
  left : a.Collapses side false rootA
  right : b.Collapses side true rootB
  split : ∀ x ∈ S, ∀ y ∈ S, side x ≠ side y →
    h ≤ a.value x y ∧ h ≤ b.value x y
  budget : ∀ x ∈ S, ∀ y ∈ S, a.value x y + b.value x y =
    d x y + (if side x != side y then h else 0)

namespace Couple
variable {S : Finset ℕ} {d : ℕ → ℕ → ℝ} {g : Diagram}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

private theorem common {e : ℕ} {b : ℕ → Bool} {c : Bool}
    {a z : Quotient S} {ra rz : ℕ} {h : ℝ}
    (run : Executes g μ v) (loc : Located g S) (he : e ∈ g.arcs)
    (send : a.Collapses b c ra) (recv : z.Collapses b (!c) rz)
    (hs : b (g.sender e) = c) (hr : b (g.receiver e) = !c)
    (ha : h ≤ a.value (g.sender e) (g.receiver e))
    (hz : h ≤ z.value (g.sender e) (g.receiver e)) :
    a.spend g μ v e + z.spend g μ v e ≤
      (a.value (g.sender e) (g.receiver e) + z.value (g.sender e) (g.receiver e) - h) *
        amount g μ v e + h * refund g μ v b e := by
  have one := Quotient.sender run loc he send hs
  have two := Quotient.receiver run loc he recv hr
  have p := mul_le_mul_of_nonneg_right ha
    ((g.data μ v).qNonneg run.entropy e (boundary g b) (splits g b))
  have q := mul_nonneg (sub_nonneg.mpr hz)
    (sub_nonneg.mpr (upper run e (boundary g b) off))
  unfold refund
  linarith only [one,two,p,q]

variable (k : Couple S d)

theorem cost (run : Executes g μ v) (loc : Located g S) {e : ℕ} (he : e ∈ g.arcs) :
    k.a.spend g μ v e + k.b.spend g μ v e ≤
      d (g.sender e) (g.receiver e) * amount g μ v e +
        k.h * (if k.side (g.sender e) != k.side (g.receiver e)
          then refund g μ v k.side e else 0) := by
  obtain ⟨hx,hy⟩ := loc.arcs e he
  have total := k.budget _ hx _ hy
  by_cases cross : k.side (g.sender e) ≠ k.side (g.receiver e)
  · rw [if_pos (bne_iff_ne.mpr cross)] at total ⊢
    obtain ⟨ha,hb⟩ := k.split _ hx _ hy cross
    cases hs : k.side (g.sender e) with
    | false =>
      have hr : k.side (g.receiver e) = true := by simpa [hs] using cross
      have out := common run loc he k.left k.right hs hr ha hb
      rwa [total,add_sub_cancel_right] at out
    | true =>
      have hr : k.side (g.receiver e) = false := by simpa [hs] using cross
      have out := common run loc he k.right k.left hs hr hb ha
      rw [add_comm (k.b.value _ _),total,add_sub_cancel_right] at out
      rwa [add_comm (k.b.spend _ _ _ _)] at out
  · simp only [not_not] at cross
    simp only [cross,bne_self_eq_false,Bool.false_eq_true,if_false,add_zero,mul_zero] at total ⊢
    have out := add_le_add (k.a.basic run loc he) (k.b.basic run loc he)
    rwa [← add_mul,total] at out

include k in
theorem combine (run : Executes g μ v) (loc : Located g S) (small : Small (S.card-1))
    (nd : g.arcs.Nodup) (src : ∀ i ∈ g.ids, ∃ e, g.sender e = g.src i) :
    bill g.ids (fun i => d (g.src i) (g.dst i)) (g.data μ v).r ≤
      bill g.arcs (fun e => d (g.sender e) (g.receiver e)) (amount g μ v) := by
  have debt := k.a.accounting run loc small nd src
  have owed := k.b.accounting run loc small nd src
  have credit := sep run k.side nd src
  have lhs :
      bill g.ids (fun i => k.a.value (g.src i) (g.dst i)) (g.data μ v).r +
      bill g.ids (fun i => k.b.value (g.src i) (g.dst i)) (g.data μ v).r =
      bill g.ids (fun i => d (g.src i) (g.dst i)) (g.data μ v).r +
      k.h * bill g.ids (changeBy off (splits g k.side)) (g.data μ v).r := by
    rw [← bill_add,← bill_mul,← bill_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    obtain ⟨hx,hy⟩ := loc.ids i hi
    dsimp only
    rw [k.budget _ hx _ hy]
    by_cases x : k.side (g.src i) = k.side (g.dst i) <;>
      simp [changeBy,flag,bitVal,off,splits,x]
  have rhs : (g.arcs.map (k.a.spend g μ v)).sum + (g.arcs.map (k.b.spend g μ v)).sum ≤
      bill g.arcs (fun e => d (g.sender e) (g.receiver e)) (amount g μ v) +
      k.h * bill g.ids (changeBy off (splits g k.side)) (g.data μ v).r := by
    rw [credit]
    suffices ∀ l : List ℕ, l ⊆ g.arcs →
        (l.map (k.a.spend g μ v)).sum + (l.map (k.b.spend g μ v)).sum ≤
        bill l (fun e => d (g.sender e) (g.receiver e)) (amount g μ v) +
        k.h * (l.map fun e => if k.side (g.sender e) != k.side (g.receiver e)
          then refund g μ v k.side e else 0).sum from this _ (fun _ h => h)
    intro l
    induction l with
    | nil => simp [bill]
    | cons e l ih =>
      intro sub
      have first := k.cost run loc (sub List.mem_cons_self)
      have rest := ih (fun _ he => sub (List.mem_cons_of_mem _ he))
      simp only [bill,List.map_cons,List.sum_cons] at rest ⊢
      linarith only [first,rest]
  exact le_of_add_le_add_right (lhs.symm.trans_le ((add_le_add debt owed).trans rhs))

end Couple
end PaperTools.Merger
