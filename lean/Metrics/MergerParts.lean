import Metrics.MergerBase

/-!
For a side of a cut, the other side becomes a single vertex.
Its incident directions are *exactly* the cut, with the original order.
We implement the induced schedule by restricting the list of directions.
-/
noncomputable section
namespace PaperTools.Merger
open Diagram NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive Feedback

def boundary (g : Diagram) (b : ℕ → Bool) :=
  g.arcs.filter fun e => b (g.sender e) != b (g.receiver e)

def splits (g : Diagram) (b : ℕ → Bool) : Bits :=
  fun i => b (g.src i) != b (g.dst i)

theorem reached {g : Diagram} {b : ℕ → Bool} {x y : ℕ}
    (r : g.Reach (boundary g b) x y) : b y = b x := by
  induction r with
  | root => rfl
  | forward ha hf _ ih =>
    simp [boundary,ha] at hf
    exact hf.symm.trans ih
  | backward ha hf _ ih =>
    simp [boundary,ha] at hf
    exact hf.trans ih

structure Quotient (S : Finset ℕ) where
  f : ℕ → ℕ
  sites : Finset ℕ
  m : ℕ → ℕ → ℝ
  metric : Semi sites m
  into : ∀ x ∈ S, f x ∈ sites
  fewer : sites.card ≤ S.card - 1

namespace Quotient

variable {S : Finset ℕ} (q : Quotient S) (g : Diagram)

def value (x y : ℕ) : ℝ := q.m (q.f x) (q.f y)

def kept : Bits := fun i => q.f (g.src i) != q.f (g.dst i)

def incident (x : ℕ) := boundary g fun y => decide (q.f y = x)

def child : Child ℝ where
  dirs := g.arcs.filter (fun e => q.f (g.sender e) != q.f (g.receiver e))
  block := fun x => q.f (x / 2)
  boundary := q.incident g
  price := fun e => q.value (g.sender e) (g.receiver e)
  coeff := fun i => q.value (g.src i) (g.dst i)

@[simp] theorem block_eq (x : ℕ) : (q.child g).block (node x) = q.f x := by
  change q.f (2*x/2) = _
  congr 1; omega

theorem mem_dirs (e : ℕ) :
    e ∈ (q.child g).dirs ↔ e ∈ g.arcs ∧ q.f (g.sender e) ≠ q.f (g.receiver e) := by
  simp [child]

theorem geometry (nd : g.arcs.Nodup) (src : ∀ i ∈ g.ids, ∃ e, g.sender e = g.src i) :
    Geometry g (q.child g) where
  unique := nd.filter _
  directions := by simp only [block_eq,mem_dirs,implies_true]
  boundary := by
    intro b e
    rw [mem_dirs,block_eq,block_eq]
    change e ∈ boundary g (fun y => decide (q.f y = b)) ↔ _
    simp only [boundary,List.mem_filter,bne_iff_ne,ne_eq]
    by_cases hs : q.f (g.sender e) = b <;> by_cases hr : q.f (g.receiver e) = b
    · simp [hs,hr]
    · simp [hs,hr,Ne.symm hr]
    · simp [hs,hr]
    · simp [hs,hr]
  source := src

variable {g}

theorem nonneg {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ q.value x y :=
  q.metric.nonneg _ (q.into x hx) _ (q.into y hy)

theorem zero {x y : ℕ} (hx : x ∈ S) (eq : q.f x = q.f y) : q.value x y = 0 := by
  rw [value,← eq,q.metric.diag _ (q.into x hx)]

theorem lower (small : Small (S.card-1)) (loc : Located g S) (geo : Geometry g (q.child g)) :
    ExecutableLower g (q.child g) := by
  apply small g _ q.sites q.m q.fewer q.metric geo
  · intro i hi
    rw [source,sink,block_eq,block_eq]
    exact ⟨q.into _ (loc.ids i hi).1,q.into _ (loc.ids i hi).2,rfl⟩
  · intro e he
    rw [orig,dest,block_eq,block_eq]
    obtain ⟨hs,hr⟩ := loc.arcs e ((q.mem_dirs g e).mp he).1
    exact ⟨q.into _ hs,q.into _ hr,rfl⟩

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

def spend (g : Diagram) (μ : Law Ω) (v : ℕ → Ω → ℕ) (e : ℕ) :=
  q.value (g.sender e) (g.receiver e) *
    ((g.data μ v).q e (q.incident g (q.f (g.receiver e))) off -
      (g.data μ v).q e (q.incident g (q.f (g.sender e))) (q.kept g))

theorem sum_filtered {X : Type} (l : List X) (b : X → Bool) (f : X → ℝ) :
    ((l.filter b).map f).sum = (l.map fun i => if b i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : b a = true <;> simp [h,ih]

theorem accounting (run : Executes g μ v) (loc : Located g S) (small : Small (S.card-1))
    (nd : g.arcs.Nodup) (src : ∀ i ∈ g.ids, ∃ e, g.sender e = g.src i) :
    bill g.ids (fun i => q.value (g.src i) (g.dst i)) (g.data μ v).r ≤
      (g.arcs.map (q.spend g μ v)).sum := by
  let a := q.child g
  have geo := q.geometry g nd src
  have ok : Pairing.Permitted (g.data μ v) (.contract 1 a off (q.kept g)) := by
    refine ⟨zero_le_one,?_,?_,?_,?_⟩
    · intro e he
      obtain ⟨hs,hr⟩ := loc.arcs e ((q.mem_dirs g e).mp he).1
      exact q.nonneg hs hr
    · intro i hi
      exact q.nonneg (loc.ids i hi).1 (loc.ids i hi).2
    · simp [off]
    · intro i _ he
      change (q.child g).block (node (g.src i)) ≠ (q.child g).block (node (g.dst i))
      rw [block_eq,block_eq]
      simpa [off,kept] using he
  have sg : Pairing.SameGraph g g := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h := upgrade sg run geo ((q.lower small loc geo).vanishing geo) _ _ _ ok
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    change q.value _ _ * _ = q.value _ _ * changeBy off (q.kept g) i * _
    by_cases he : q.f (g.src i) = q.f (g.dst i)
    · rw [q.zero (loc.ids i hi).1 he,zero_mul,zero_mul,zero_mul]
    · simp [changeBy,flag,bitVal,kept,off,he]
  · unfold charge
    change ((g.arcs.filter (fun e => q.f (g.sender e) != q.f (g.receiver e))).map _).sum = _
    rw [sum_filtered]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    by_cases eq : q.f (g.sender e) = q.f (g.receiver e)
    · simp [eq,spend,q.zero (loc.arcs e he).1 eq]
    · rw [if_pos (bne_iff_ne.mpr eq)]
      have tgt : g.target e = g.receiver e := by rw [target,if_pos he]
      change q.value _ _ * ((g.data μ v).q e ((q.child g).boundary
        ((q.child g).block (node (g.target e)))) off - (g.data μ v).q e
        ((q.child g).boundary ((q.child g).block (node (g.sender e)))) _) = _
      rw [tgt,block_eq,block_eq]
      rfl

end Quotient
end PaperTools.Merger
