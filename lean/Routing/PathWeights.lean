import Routing.FlowPaths
import Routing.Physical

/-!
# Integer path batches with actual physical walks

Expand a simple path into an ordered list of hops, keeping the identity
and orientation of every physical edge. Round down every path rate in one
common block. A zero-bit batch is a trivial walk at its source.
-/
noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow

variable {V E : Type} {a b : E → V}

theorem Chain.walk {u v : E → V} {s t : V} {S : Finset V} {P : Finset E}
    (h : Chain u v s t S P)
    (orient : ∀ e, (u e = a e ∧ v e = b e) ∨ (u e = b e ∧ v e = a e)) :
    ∃ path, Physical.Walk a b s t path ∧
      ∀ (x : ℝ) (e : E), Physical.charge x e path = if e ∈ P then x else 0 := by
  induction h with
  | stop t => exact ⟨[],.stay t,by simp [Physical.charge]⟩
  | @step e t S P tail fresh ih =>
    obtain ⟨path,walk,used⟩ := ih
    have mark (d : Bool) (x : ℝ) (f : E) :
        Physical.charge x f ((e,d)::path) = if f ∈ insert e P then x else 0 := by
      rw [Physical.charge,used]
      have out : e ∉ P := fun he => fresh (tail.vertices e he)
      by_cases eq : e = f
      · subst f; simp [out]
      · simp [eq,Ne.symm eq]
    rcases orient e with ⟨he,ht⟩ | ⟨he,ht⟩
    · rw [ht] at walk
      rw [he]
      exact ⟨_,.forward e walk,mark true⟩
    · rw [ht] at walk
      rw [he]
      exact ⟨_,.backward e walk,mark false⟩

theorem rounded_walk {s t : V} {P : Finset E} {q : ℝ} (N : ℕ)
    (nn : 0 ≤ q) (ok : 0 < q → Simple a b s t P) :
    ∃ path, Physical.Walk a b s (if ⌊(N : ℝ)*q⌋₊ = 0 then s else t) path ∧
      ∀ e, Physical.charge (⌊(N : ℝ)*q⌋₊ : ℝ) e path ≤
        (N : ℝ) * (if e ∈ P then q else 0) := by
  by_cases pos : ⌊(N : ℝ)*q⌋₊ = 0
  · rw [if_pos pos]
    refine ⟨[],.stay s,?_⟩
    intro e
    rw [Physical.charge]
    exact mul_nonneg (Nat.cast_nonneg _) (by split <;> first | exact nn | exact le_rfl)
  · rw [if_neg pos]
    obtain ⟨u,v,S,orient,chain⟩ := ok (nn.lt_of_ne (fun eq => by simp [← eq] at pos))
    obtain ⟨path,walk,used⟩ := chain.walk orient
    refine ⟨path,walk,?_⟩
    intro e
    rw [used]
    by_cases mem : e ∈ P
    · rw [if_pos mem,if_pos mem]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) nn)
    · simp [mem]

variable [Fintype E] {φ : ℕ → V} {base : Diagram} {r : ℕ → ℝ} {c : E → ℝ}

def PathRouted (φ : ℕ → V) (base : Diagram) (a b : E → V) (r : ℕ → ℝ) (c : E → ℝ) : Prop :=
  PathRoutes (fun i : base.ids.toFinset => φ (base.src i)) (fun i => φ (base.dst i)) a b
    (fun i => r i) c

theorem routed_paths_iff [Fintype V] (hr : ∀ i ∈ base.ids, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Routed φ base a b r c ↔ PathRouted φ base a b r c :=
  route_paths_iff (I := ↥base.ids.toFinset)
    (fun i => hr i (List.mem_toFinset.mp i.property)) hc

/-- With a common N, rounding each path down preserves all shared edge
capacities and loses at most one bit per possible edge subset. -/
theorem PathRouted.approx (h : PathRouted φ base a b r c) (δ : ℝ) (pos : 0 < δ) :
    ∃ (N : ℕ) (m : ℕ → Finset E → ℕ) (paths : ℕ → Finset E → List (E × Bool)),
    0 < N ∧ (∀ i ∈ base.ids, ∀ P, Physical.Walk a b (φ (base.src i))
      (φ (if m i P = 0 then base.src i else base.dst i)) (paths i P)) ∧
    (∀ e, ∑ i : base.ids.toFinset, ∑ P, Physical.charge (m i P : ℝ) e (paths i P) ≤
      (N:ℝ) * c e) ∧ ∀ i ∈ base.ids, (N:ℝ) * (r i - δ) ≤ ∑ P, (m i P : ℝ) := by
  obtain ⟨x,nn,simple,total,fit⟩ := h
  obtain ⟨N,large⟩ := exists_nat_gt ((Fintype.card (Finset E) : ℝ) / δ)
  have hn : 0 < N := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg _) pos.le).trans_lt large
  choose path walk used using fun i P => rounded_walk N (nn i P) (simple i P)
  let m := fun (i : ℕ) (P : Finset E) =>
    if hi : i ∈ base.ids.toFinset then ⌊(N:ℝ) * x ⟨i,hi⟩ P⌋₊ else 0
  let paths := fun (i : ℕ) (P : Finset E) =>
    if hi : i ∈ base.ids.toFinset then path ⟨i,hi⟩ P else []
  refine ⟨N,m,paths,hn,?_,?_,?_⟩
  · intro i hi P
    have hm := List.mem_toFinset.mpr hi
    simp only [paths,m,dif_pos hm,apply_ite φ]
    exact walk ⟨i,hm⟩ P
  · intro e
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fit e) (Nat.cast_nonneg N))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [PathSplit.Load,mul_sum]
    apply sum_le_sum
    intro P _
    simp only [m,paths,dif_pos i.property]
    exact used i P e
  · intro i hi
    have hm := List.mem_toFinset.mpr hi
    let j : base.ids.toFinset := ⟨i,hm⟩
    have low := sum_le_sum (s := univ)
      (fun P _ => (Nat.lt_floor_add_one ((N:ℝ) * x j P)).le)
    rw [← mul_sum,total j,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at low
    simp only [m,dif_pos hm]
    change (N:ℝ) * (r j - δ) ≤ ∑ P, (⌊(N:ℝ) * x j P⌋₊ : ℝ)
    linarith only [low,(div_lt_iff₀ pos).mp large]

end PaperTools.Flow
