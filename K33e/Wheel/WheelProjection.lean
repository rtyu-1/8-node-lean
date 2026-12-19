import K33e.Wheel.WheelProfile
import K33e.Wheel.WheelExtension
import K33e.Wheel.WheelNormalize

/-!
# Rotating a finite spoke profile

Fold the wheel into two half-circles, then start at a sampled point
minimizing the sum of the two antipodal spokes. Crossing the seam swaps
the two sides. The rotated profile has the same radial and arc lengths.
-/
namespace K33e.Wheel.Profile
noncomputable section
open Classical Theta

namespace Rotation
variable {m z x y : ℝ} {P : ℝ → ℝ} {F : Bool → ℝ → ℝ}

def fold (m x : ℝ) : Vertex := if x ≤ m then (false,x) else (true,x-m)

def half (m : ℝ) (P : ℝ → ℝ) (i : Bool) (x : ℝ) := if i then P (x+m) else P x

def arc (m : ℝ) (u v : Vertex) :=
  if u.1 = v.1 then |u.2-v.2| else m-|u.2-v.2|

def turn (m z : ℝ) (u : Vertex) :=
  if z ≤ u.2 then (u.1,u.2-z) else (!u.1,u.2-z+m)

def rotate (m z : ℝ) (F : Bool → ℝ → ℝ) (i : Bool) (x : ℝ) :=
  if x+z ≤ m then F i (x+z) else F (!i) (x+z-m)

theorem fold_bounds (hx : 0 ≤ x ∧ x ≤ 2*m) :
    0 ≤ (fold m x).2 ∧ (fold m x).2 ≤ m := by
  unfold fold
  split <;> dsimp only <;> constructor <;> linarith

theorem fold_rad (m : ℝ) (P : ℝ → ℝ) (x : ℝ) :
    half m P (fold m x).1 (fold m x).2 = P x := by
  unfold fold
  split <;> simp [half]

private theorem same_half (h : -m ≤ x-y ∧ x-y ≤ m) :
    circleDist m x y = |x-y| := by
  exact min_eq_left (by linarith only [abs_le.mpr h])

private theorem other_half (h : -m ≤ x-y ∧ x-y ≤ m) :
    circleDist m x (y+m) = m - |x-y| := by
  rw [circleDist, abs_of_nonpos (by linarith : x-(y+m) ≤ 0)]
  rw [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

theorem fold_arc (hx : 0 ≤ x ∧ x ≤ 2*m) (hy : 0 ≤ y ∧ y ≤ 2*m) :
    arc m (fold m x) (fold m y) = circleDist m x y := by
  unfold fold
  split <;> split
  · simp only [arc, if_true]
    exact (same_half (by constructor <;> linarith)).symm
  · have h := other_half (x := x) (y := y-m) (m := m) (by constructor <;> linarith)
    rw [sub_add_cancel] at h
    exact h.symm
  · have h := other_half (x := y) (y := x-m) (m := m) (by constructor <;> linarith)
    rw [sub_add_cancel, circleDist, abs_sub_comm y x, abs_sub_comm y (x-m)] at h
    exact h.symm
  · simp only [arc, if_true, sub_sub_sub_cancel_right]
    exact (same_half (by constructor <;> linarith)).symm

theorem turn_bounds (hz : 0 ≤ z ∧ z ≤ m) (u : Vertex) (hu : 0 ≤ u.2 ∧ u.2 ≤ m) :
    0 ≤ (turn m z u).2 ∧ (turn m z u).2 ≤ m := by
  unfold turn
  split <;> dsimp only <;> constructor <;> linarith

private theorem seam (hx : z ≤ x) (hy : y < z) (range : x-y ≤ m) :
    |x-z-(y-z+m)| = m-|x-y| := by
  rw [abs_of_nonpos (by linarith : x-z-(y-z+m) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
  ring

theorem turn_arc (z : ℝ) (u v : Vertex) (hu : 0 ≤ u.2 ∧ u.2 ≤ m)
    (hv : 0 ≤ v.2 ∧ v.2 ≤ m) :
    arc m (turn m z u) (turn m z v) = arc m u v := by
  unfold turn
  split <;> split
  · simp only [arc, sub_sub_sub_cancel_right]
  · next h g =>
      simp only [arc, seam h (lt_of_not_ge g) (by linarith : u.2-v.2 ≤ m)]
      cases u.1 <;> cases v.1 <;> simp
  · next h g =>
      simp only [arc, abs_sub_comm (u.2-z+m), seam g (lt_of_not_ge h) (by linarith : v.2-u.2 ≤ m),
        abs_sub_comm v.2 u.2]
      cases u.1 <;> cases v.1 <;> simp
  · simp only [arc, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    cases u.1 <;> cases v.1 <;> simp

def Wrap (m : ℝ) (F : Bool → ℝ → ℝ) := ∀ i, F i m = F (!i) 0

def Lipschitz (m : ℝ) (F : Bool → ℝ → ℝ) :=
  ∀ i, ∀ x y, 0 ≤ x → x ≤ y → y ≤ m → |F i x - F i y| ≤ y - x

theorem half_wrap (hm : 0 ≤ m)
    (lip : ∀ x y, 0 ≤ x ∧ x ≤ 2*m → 0 ≤ y ∧ y ≤ 2*m → |P x-P y| ≤ circleDist m x y) :
    Wrap m (half m P) := by
  have bound := lip (m+m) 0 (by constructor <;> linarith) (by constructor <;> linarith)
  have h := bound.trans (min_le_right _ _)
  rw [sub_zero, abs_of_nonneg (add_nonneg hm hm)] at h
  intro i
  cases i
  · simp [half]
  · simp only [half, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    linarith only [abs_le.mp h]

theorem half_lip
    (lip : ∀ x y, 0 ≤ x ∧ x ≤ 2*m → 0 ≤ y ∧ y ≤ 2*m → |P x-P y| ≤ circleDist m x y) :
    Lipschitz m (half m P) := by
  intro i x y hx le hy
  cases i
  · have b := lip x y (by constructor <;> linarith) (by constructor <;> linarith)
    refine le_trans (b.trans (min_le_left _ _)) ?_
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    linarith
  · have b := lip (x+m) (y+m) (by constructor <;> linarith) (by constructor <;> linarith)
    refine le_trans (b.trans (min_le_left _ _)) ?_
    rw [add_sub_add_right_eq_sub, abs_of_nonpos (sub_nonpos.mpr le)]
    linarith

theorem rotate_start (hz : 0 ≤ z ∧ z ≤ m) (i : Bool) :
    rotate m z F i 0 = F i z := by simp [rotate, hz.2]

theorem rotate_wrap (hz : 0 ≤ z ∧ z ≤ m) (w : Wrap m F) : Wrap m (rotate m z F) := by
  intro i
  rw [rotate_start hz]
  unfold rotate
  split
  · have eq : z = 0 := by linarith
    rw [eq, add_zero, w]
  · rw [add_sub_cancel_left]

theorem rotate_lip (hz : 0 ≤ z ∧ z ≤ m) (w : Wrap m F) (l : Lipschitz m F) :
    Lipschitz m (rotate m z F) := by
  intro i x y hx le hy
  unfold rotate
  split <;> split
  · exact (l _ _ _ (by linarith) (by linarith) (by linarith)).trans (by linarith)
  · have a := l i (x+z) m (by linarith) (by linarith) le_rfl
    rw [w] at a
    have b := l (!i) 0 (y+z-m) le_rfl (by linarith) (by linarith)
    linarith only [a, b, abs_sub_le (F i (x+z)) (F (!i) 0) (F (!i) (y+z-m))]
  · linarith
  · exact (l _ _ _ (by linarith) (by linarith) (by linarith)).trans (by linarith)

theorem recover (w : Wrap m F) (z : ℝ) (u : Vertex) (hu : 0 ≤ u.2 ∧ u.2 ≤ m) (i : Bool) :
    rotate m z F i (turn m z u).2 = if z ≤ u.2 then F i u.2 else F (!i) u.2 := by
  unfold turn
  split
  · simp [rotate, hu.2]
  · dsimp only
    have e : u.2-z+m+z = u.2+m := by ring
    simp only [rotate, e, add_sub_cancel_right]
    split
    · have eq : u.2 = 0 := by linarith
      rw [eq, zero_add, w]
    · rfl

theorem turn_rad (w : Wrap m F) (z : ℝ) (u : Vertex) (hu : 0 ≤ u.2 ∧ u.2 ≤ m) :
    rotate m z F (turn m z u).1 (turn m z u).2 = F u.1 u.2 := by
  rw [recover w z u hu]
  unfold turn
  split <;> simp

theorem turn_sum (w : Wrap m F) (z : ℝ) (u : Vertex) (hu : 0 ≤ u.2 ∧ u.2 ≤ m) :
    rotate m z F false (turn m z u).2 + rotate m z F true (turn m z u).2 =
    F false u.2 + F true u.2 := by
  rw [recover w z u hu, recover w z u hu]
  split <;> simp [add_comm]

end Rotation

open Rotation

/-- A finite wheel profile with its lowest sampled antipodal sum at the
seam. No genericity, strict positivity or distinctness is required. -/
theorem projection {V : Type} {m : ℝ} {t p : V → ℝ} (vs : List V) (hm : 0 ≤ m)
    (bounds : ∀ x ∈ vs, 0 ≤ t x ∧ t x ≤ 2*m) (positive : ∀ x ∈ vs, 0 ≤ p x)
    (lip : ∀ x ∈ vs, ∀ y ∈ vs, |p x-p y| ≤ Theta.circleDist m (t x) (t y)) :
    Nonempty (Projection vs m t p) := by
  obtain ⟨P, old, pos, ext⟩ := circle_extension vs hm bounds positive lip
  let F := half m P
  let u := fun x => fold m (t x)
  have range : ∀ x ∈ vs, 0 ≤ (u x).2 ∧ (u x).2 ≤ m :=
    fun x hx => fold_bounds (bounds x hx)
  let samples := (0 :: vs.map (fun x => (u x).2)).toFinset
  have nonempty : samples.Nonempty := ⟨0, by simp [samples]⟩
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image samples (fun a => F false a + F true a) nonempty
  have boundZ : 0 ≤ z ∧ z ≤ m := by
    simp only [samples, List.mem_toFinset, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨x,hx,rfl⟩
    · exact ⟨le_rfl, hm⟩
    · exact range x hx
  let f := fun x => turn m z (u x)
  let pts := (0 :: m :: vs.map (fun x => (f x).2)).toFinset
  have within : ∀ y ∈ pts, 0 ≤ y ∧ y ≤ m := by
    intro y hy
    simp only [pts, List.mem_toFinset, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | rfl | ⟨x,hx,rfl⟩
    · exact ⟨le_rfl, hm⟩
    · exact ⟨hm, le_rfl⟩
    · exact turn_bounds boundZ _ (range x hx)
  let X : Grid := ⟨pts, m, by simp [pts], by simp [pts], within⟩
  let B := rotate m z F
  have seam : Wrap m F := half_wrap hm ext
  have seam' : Wrap m B := rotate_wrap boundZ seam
  have lips : Lipschitz m B := rotate_lip boundZ seam (half_lip ext)
  refine normalize vs X B f rfl ?_ seam' ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact List.mem_toFinset.mpr (.tail _ (.tail _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  · intro i x hx y hy xy
    exact lips i x y (within x hx).1 xy (within y hy).2
  · intro y hy
    change y ∈ pts at hy
    simp only [pts, List.mem_toFinset, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | rfl | ⟨x,hx,rfl⟩
    · exact le_rfl
    · rw [seam', seam' true]
      simp [add_comm]
    · unfold B f
      rw [turn_sum seam z _ (range x hx), rotate_start boundZ, rotate_start boundZ]
      exact least _ (List.mem_toFinset.mpr (.tail _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
  · intro x hx
    unfold B f
    rw [turn_rad seam z _ (range x hx)]
    exact (fold_rad m P (t x)).trans (old x hx)
  · intro x hx y hy
    exact (turn_arc z (u x) (u y) (range x hx) (range y hy)).trans
      (fold_arc (bounds x hx) (bounds y hy))
  · intro i x _
    unfold B rotate F half
    split_ifs <;> exact pos _

end
end K33e.Wheel.Profile
