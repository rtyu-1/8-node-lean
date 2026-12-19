import K33e.Wheel.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three-path part of the wheel decomposition.
Real-valued coordinates are allowed anywhere along an arm, including
both ends. All threshold integrals below are finite sums. -/

namespace K33e.Wheel.Theta
noncomputable section

/-- The shortest arm has length D. An arm of length D + 2a loses a
segment of length a at each end. -/
def clip (D a x : ℝ) := min D (max 0 (x - a))
def circlePos (D a x : ℝ) := x - clip D a x
def circleDist (a x y : ℝ) := min |x - y| (2*a - |x - y|)
def height (D a x : ℝ) := min x (min (D + 2*a - x) a)
def left (D a x : ℝ) := min x (D + 2*a - x + D)
def right (D a x : ℝ) := min (D + 2*a - x) (x + D)
def along (D a x y : ℝ) := min |x - y| (D + 2*a - |x - y| + D)
def across (D a b x y : ℝ) :=
  min (left D a x + left D b y) (right D a x + right D b y)

structure OnArm (D a x : ℝ) : Prop where
  short : 0 ≤ D
  extra : 0 ≤ a
  lo : 0 ≤ x
  hi : x ≤ D + 2*a

variable {D a b x y : ℝ}

theorem clip_bounds (h : OnArm D a x) : 0 ≤ clip D a x ∧ clip D a x ≤ D :=
  ⟨le_min h.short (le_max_left _ _), min_le_left _ _⟩

theorem circle_bounds (h : OnArm D a x) : 0 ≤ circlePos D a x ∧ circlePos D a x ≤ 2*a := by
  obtain ⟨hD,ha,hx,hu⟩ := h
  unfold circlePos clip
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem project (h : OnArm D a x) :
    left D a x = height D a x + clip D a x ∧
    right D a x = height D a x + D - clip D a x ∧
    circleDist a (circlePos D a x) 0 = height D a x := by
  have hc := (circle_bounds h).1
  obtain ⟨hD,ha,hx,hu⟩ := h
  rw [circleDist, sub_zero, abs_of_nonneg hc]
  unfold left right height circlePos clip
  simp only [min_def, max_def]
  constructor
  · split_ifs <;> linarith
  constructor <;> split_ifs <;> linarith

theorem across_split (hx : OnArm D a x) (hy : OnArm D b y) :
    across D a b x y = circleDist a (circlePos D a x) 0 +
      circleDist b (circlePos D b y) 0 +
      min (clip D a x + clip D b y) (2*D - clip D a x - clip D b y) := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := project hx
  obtain ⟨hy₁,hy₂,hy₃⟩ := project hy
  rw [across, hx₁, hx₂, hx₃, hy₁, hy₂, hy₃]
  simp only [min_def]
  split_ifs <;> linarith

theorem ordered_split (hx : OnArm D a x) (hy : OnArm D a y) (hxy : x ≤ y) :
    along D a x y = |clip D a x - clip D a y| + circleDist a (circlePos D a x) (circlePos D a y) := by
  have hD := hx.short
  have ha := hx.extra
  have hz : clip D a x ≤ clip D a y :=
    min_le_min le_rfl (max_le_max le_rfl (by linarith))
  have ht : circlePos D a x ≤ circlePos D a y := by
    unfold circlePos clip
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have alt : circlePos D a y - circlePos D a x ≤ a ∨ clip D a y - clip D a x = D := by
    have x0 := hx.lo
    have y1 := hy.hi
    unfold circlePos clip
    simp only [min_def, max_def]
    split_ifs <;> first | left; linarith | right; linarith
  have hz' : clip D a y - clip D a x ≤ D := by linarith [(clip_bounds hx).1, (clip_bounds hy).2]
  rw [along, circleDist, abs_of_nonpos (sub_nonpos.mpr hxy),
    abs_of_nonpos (sub_nonpos.mpr hz), abs_of_nonpos (sub_nonpos.mpr ht)]
  unfold circlePos at alt ⊢
  simp only [min_def]
  rcases alt with alt | alt <;> split_ifs <;> linarith

theorem along_split (hx : OnArm D a x) (hy : OnArm D a y) :
    along D a x y = |clip D a x - clip D a y| + circleDist a (circlePos D a x) (circlePos D a y) := by
  rcases le_total x y with h|h
  · exact ordered_split hx hy h
  · simpa only [along, circleDist, abs_sub_comm y x, abs_sub_comm (clip D a y) (clip D a x),
      abs_sub_comm (circlePos D a y) (circlePos D a x)] using ordered_split hy hx h

/-! A finite common grid for all threshold functions. -/

abbrev Band := ℝ × ℝ

def bands : List ℝ → ℝ → ℝ → List Band
  | [], l, h => [(l,h)]
  | x :: xs, l, h =>
    if l < x ∧ x < h then bands xs l x ++ bands xs x h else bands xs l h

theorem bands_valid (xs : List ℝ) {l h : ℝ} (lh : l ≤ h) :
    ∀ p ∈ bands xs l h, l ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ h ∧
    ∀ x ∈ xs, x ≤ p.1 ∨ p.2 ≤ x := by
  induction xs generalizing l h with
  | nil => simp [bands, lh]
  | cons x xs ih =>
    intro p hp
    rw [bands] at hp
    split at hp
    · rename_i hx
      rcases List.mem_append.mp hp with hp|hp
      · obtain ⟨hl,hm,hh,hs⟩ := ih hx.1.le p hp
        exact ⟨hl,hm,hh.trans hx.2.le,List.forall_mem_cons.mpr ⟨Or.inr hh, hs⟩⟩
      · obtain ⟨hl,hm,hh,hs⟩ := ih hx.2.le p hp
        exact ⟨hx.1.le.trans hl,hm,hh,List.forall_mem_cons.mpr ⟨Or.inl hl, hs⟩⟩
    · rename_i hx
      obtain ⟨hl,hm,hh,hs⟩ := ih lh p hp
      have hhx : x ≤ p.1 ∨ p.2 ≤ x := by
        by_contra! h'
        exact hx ⟨hl.trans_lt h'.1, h'.2.trans_le hh⟩
      exact ⟨hl,hm,hh,List.forall_mem_cons.mpr ⟨hhx,hs⟩⟩

def weighted (bs : List Band) (f : ℝ → ℝ) :=
  (bs.map fun p => (p.2 - p.1) * f p.2).sum

theorem telescope (xs : List ℝ) (l h : ℝ) (F : ℝ → ℝ) :
    ((bands xs l h).map fun p => F p.2 - F p.1).sum = F h - F l := by
  induction xs generalizing l h with
  | nil => simp [bands]
  | cons x xs ih =>
    rw [bands]
    split
    · rw [List.map_append, List.sum_append, ih, ih]
      ring
    · exact ih l h

/-- For two thresholds r,s and four possible observations u,v,w,z,
this is the integral from zero up to a variable endpoint t. -/
def integral (r s u v w z t : ℝ) :=
  z*t + (v-z)*min t r + (w-z)*min t s + (u-v-w+z)*min t (min r s)

def select (r s u v w z t : ℝ) :=
  if t ≤ r then (if t ≤ s then u else v) else (if t ≤ s then w else z)

theorem integral_step {r s l h : ℝ} (u v w z : ℝ) (lh : l ≤ h)
    (hr : r ≤ l ∨ h ≤ r) (hs : s ≤ l ∨ h ≤ s) :
    integral r s u v w z h - integral r s u v w z l =
      (h-l)*select r s u v w z h := by
  unfold integral select
  by_cases h1 : h ≤ r
  · by_cases h2 : h ≤ s
    · have h3 := le_min h1 h2
      rw [if_pos h1, if_pos h2, min_eq_left h1, min_eq_left h2, min_eq_left h3,
        min_eq_left (lh.trans h1), min_eq_left (lh.trans h2), min_eq_left (lh.trans h3)]
      ring
    · have hs' := hs.resolve_right h2
      rw [if_pos h1, if_neg h2, min_eq_right (hs'.trans (lh.trans h1)), min_eq_left h1,
        min_eq_right (hs'.trans lh), min_eq_left (lh.trans h1), min_eq_right hs']
      ring
  · have hr' := hr.resolve_right h1
    by_cases h2 : h ≤ s
    · rw [if_neg h1, if_pos h2, min_eq_left (hr'.trans (lh.trans h2)), min_eq_left h2,
        min_eq_right (hr'.trans lh), min_eq_left (lh.trans h2), min_eq_right hr']
      ring
    · have hs' := hs.resolve_right h2
      have h3 := (min_le_left r s).trans hr'
      rw [if_neg h1, if_neg h2, min_eq_right (hr'.trans lh), min_eq_right (hs'.trans lh),
        min_eq_right (h3.trans lh), min_eq_right hr', min_eq_right hs', min_eq_right h3]
      ring

theorem threshold_sum {xs : List ℝ} {r s m : ℝ} (u v w z : ℝ)
    (hr : r ∈ xs) (hs : s ∈ xs) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr1 : r ≤ m) (hs1 : s ≤ m) :
    weighted (bands xs 0 m) (select r s u v w z) =
      z*m + (v-z)*r + (w-z)*s + (u-v-w+z)*min r s := by
  have h0 : integral r s u v w z 0 = 0 := by
    simp [integral, min_eq_left hr0, min_eq_left hs0, min_eq_left (le_min hr0 hs0)]
  have hm : integral r s u v w z m =
      z*m + (v-z)*r + (w-z)*s + (u-v-w+z)*min r s := by
    rw [integral, min_eq_right hr1, min_eq_right hs1,
      min_eq_right ((min_le_left r s).trans hr1)]
  unfold weighted
  conv_rhs => rw [← hm, ← sub_zero (integral r s u v w z m), ← h0,
      ← telescope xs 0 m (integral r s u v w z)]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨_,hle,_,h⟩ := bands_valid xs (hr0.trans hr1) p hp
  exact (integral_step u v w z hle (h r hr) (h s hs)).symm

end
end K33e.Wheel.Theta
