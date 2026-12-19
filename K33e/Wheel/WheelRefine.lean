import K33e.Wheel.WheelAligned

/-!
# Refining wheel summands

Each positive summand is tight along every shortest walk of the sum.
For an incomplete K₂,₃ atom, the remaining distances form a star metric
or a submetric of the square. Both decompose into binary cuts.
-/

namespace K33e.Wheel

noncomputable section
open K33e.Protection
variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V}
  {D D' : V → V → ℝ}

namespace Refinement

def Positive (z : Term V ℝ) : Prop :=
  0 < z.cost ∧ Metric (distance ℝ z.kind z.label)

theorem base_metric {a : Atom} {φ : V → Nat} (ok : ∀ x, φ x ∈ labels a) :
    Metric (distance ℝ a φ) :=
  row_metric (S := fun _ => False) (E := fun _ _ => False)
    ⟨ok, fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩

theorem pure_positive {t : Term V ℝ} (ht : PureTerm h t) : Positive t := by
  refine ⟨ht.1, base_metric ?_⟩
  intro x
  rcases ht.2 with ⟨a, _, lab⟩ | ⟨a, hub, lab⟩
  · have := lab x
    rw [a]
    simp [labels]
    omega
  · rw [a]
    by_cases eq : x = h
    · simp [eq, hub, labels]
    · have := lab x eq
      simp [labels] at this ⊢
      grind

theorem total_metric {ts : List (Term V ℝ)} (ok : ∀ t ∈ ts, Positive t) :
    Metric (sumDist ts) := by
  induction ts with
  | nil =>
    constructor <;> intros <;> simp [sumDist]
  | cons t ts ih =>
    obtain ⟨ht, rest⟩ := List.forall_mem_cons.mp ok
    exact blend_metric ht.1.le ht.2 (ih rest)

private theorem split_path {c : ℝ} (pos : 0 < c) (m : Metric D) (n : Metric D')
    {x y : V} (p : Geodesic (blend c D D') G x y) :
    Geodesic D G x y ∧ Geodesic D' G x y := by
  induction p with
  | stay => exact ⟨.stay _, .stay _⟩
  | @step a b z e _ eq ih =>
    unfold blend at eq
    have t := m.tri a z b
    have u := n.tri a z b
    have nt : D' a z = D' a b + D' b z := by
      linarith only [eq, u, mul_le_mul_of_nonneg_left t pos.le]
    have mt : D a z = D a b + D b z := by
      apply mul_left_cancel₀ pos.ne'
      linarith only [eq, nt]
    exact ⟨.step e ih.1 mt, .step e ih.2 nt⟩

theorem intrinsic_terms {ts : List (Term V ℝ)} (ok : ∀ t ∈ ts, Positive t)
    (geo : Intrinsic (sumDist ts) G) :
    ∀ t ∈ ts, Intrinsic (distance ℝ t.kind t.label) G := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht, rest⟩ := List.forall_mem_cons.mp ok
    have sides (x y : V) := split_path ht.1 ht.2 (total_metric rest) (geo x y)
    exact List.forall_mem_cons.mpr
      ⟨fun x y => (sides x y).1, ih rest (fun x y => (sides x y).2)⟩

/-- An oriented atom accompanied by the spoke tests. -/
def Placed (h : V) (k : Nat) (r : Nat → V) (t : Term V ℝ) :=
  0 < t.cost ∧ Layout t.kind t.label (fun _ => True) (clockwise r k) ∧
    ∀ x, x ≠ h → (t.label x, t.label h) ∈ spoke t.kind

theorem cut {φ : V → Nat} {c : ℝ} (pos : 0 < c) (hub : φ h = 0)
    (lab : ∀ x, φ x ≤ 1) : Placed h k r ⟨c, .cut, φ⟩ := by
  have binary (x : V) : φ x = 0 ∨ φ x = 1 := by have := lab x; omega
  refine ⟨pos, ⟨fun x => by simpa [labels] using binary x, ?_, ?_⟩, ?_⟩
  · intro x y _ _ no
    exact False.elim (no rfl)
  · intro x y _
    rcases binary x with p | p <;> rcases binary y with q | q <;> simp [p, q, rim]
  · intro x _
    rcases binary x with p | p <;> simp [hub, p, spoke]

/-- If a vertex of the two-point part is missing, take the three
singleton cuts on the other part. Otherwise use the two bit coordinates
of a square and a zero cut. All cuts label the hub zero. -/
def bitAt (missing i x : Nat) : Nat :=
  if missing < 4 then
    if i = 0 then (if x = 4 then 1 else 0)
    else if i = 1 then (if x = 5 then 1 else 0)
    else (if x = 6 then 0 else 1)
  else
    if i = 0 then (if x = 0 ∨ x = 4 ∨ x = 5 then 1 else 0)
    else if i = 1 then (if x = 2 ∨ x = 4 ∨ x = 5 then 1 else 0)
    else 0

set_option maxHeartbeats 2000000 in
private theorem missing_table :
    ∀ a x y : Fin 7, a.val ∈ [0,2,4,5] → x.val ∈ [0,2,4,5,6] → y.val ∈ [0,2,4,5,6] →
      x ≠ a → y ≠ a →
      d .k23 x.val y.val =
        d .cut (bitAt a.val 0 x.val) (bitAt a.val 0 y.val) +
        d .cut (bitAt a.val 1 x.val) (bitAt a.val 1 y.val) +
        d .cut (bitAt a.val 2 x.val) (bitAt a.val 2 y.val) := by decide

theorem incomplete {φ : V → Nat} (hub : φ h = 6)
    (ok : ∀ x, x ≠ h → φ x ∈ [0,2,4,5])
    (missing : ¬ ∀ n ∈ [0,2,4,5], ∃ x, φ x = n) {c : ℝ} (pos : 0 < c) :
    ∃ us : List (Term V ℝ), (∀ u ∈ us, Placed h k r u) ∧
      ∀ x y, sumDist us x y = c * distance ℝ .k23 φ x y := by
  obtain ⟨a, ha⟩ := Classical.not_forall.mp missing
  obtain ⟨ma, miss⟩ := Classical.not_imp.mp ha
  have valid (x) : φ x ∈ [0,2,4,5,6] := by
    by_cases e : x = h
    · simp [e, hub]
    · have := ok x e
      simp at this ⊢
      grind
  let B (i : Nat) := fun x => bitAt a i (φ x)
  let u (i : Nat) : Term V ℝ := ⟨c, .cut, B i⟩
  have good (i : Nat) : Placed h k r (u i) := by
    apply cut pos
    · simp [B, hub, bitAt]
    · intro x
      unfold B bitAt
      split_ifs <;> omega
  refine ⟨[u 0, u 1, u 2], ?_, ?_⟩
  · intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl <;> exact good _
  intro x y
  have small (z) : φ z < 7 := by have := valid z; simp at this; omega
  have alt := missing_table ⟨a, by simp at ma; omega⟩ ⟨φ x, small x⟩ ⟨φ y, small y⟩
    ma (valid x) (valid y) (fun e => miss ⟨x, congrArg Fin.val e⟩)
    (fun e => miss ⟨y, congrArg Fin.val e⟩)
  change d .k23 (φ x) (φ y) =
    d .cut (B 0 x) (B 0 y) + d .cut (B 1 x) (B 1 y) + d .cut (B 2 x) (B 2 y) at alt
  have cast (a : Atom) (f : V → Nat) (x y : V) :
      distance ℝ a f x y = (d a (f x) (f y) : ℝ) := rfl
  simp only [sumDist, blend, u, cast, alt, Nat.cast_add]
  ring

end Refinement
end
end K33e.Wheel
