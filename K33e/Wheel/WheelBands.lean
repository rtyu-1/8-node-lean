import K33e.Wheel.WheelTheta

/-! Exact cut and K₂,₃ expansions of a circle and three equal arms,
on a common finite set of thresholds for all pairs of vertices. -/

namespace K33e.Wheel.Theta
noncomputable section

def dispatch (r : ℝ) (i j : Nat) (t : ℝ) := if t ≤ r then i else j

theorem dispatch_sum (a : Atom) {xs : List ℝ} {r s m : ℝ} (i j p q : Nat)
    (hr : r ∈ xs) (hs : s ∈ xs) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr1 : r ≤ m) (hs1 : s ≤ m) :
    weighted (bands xs 0 m) (fun t => (d a (dispatch r i j t) (dispatch s p q t) : ℝ)) =
      (d a j q : ℝ)*m + ((d a i q : ℝ)-d a j q)*r +
      ((d a j p : ℝ)-d a j q)*s +
      ((d a i p : ℝ)-d a i q-d a j p+d a j q)*min r s := by
  have h : (fun t => (d a (dispatch r i j t) (dispatch s p q t) : ℝ)) =
      select r s (d a i p) (d a i q) (d a j p) (d a j q) := by
    funext t
    unfold dispatch select
    split_ifs <;> rfl
  rw [h, threshold_sum _ _ _ _ hr hs hr0 hs0 hr1 hs1]

/-- On a circle of perimeter 2a the moving half-circle cut at t separates
the two arcs ending at t and t+a. Choose half-open arcs to resolve ties. -/
def residue (a x : ℝ) := if x ≤ a then x else x - a

def cutLabel (a x : ℝ) :=
  dispatch (residue a x) (if x ≤ a then 0 else 1) (if x ≤ a then 1 else 0)

variable {a x y m : ℝ} {xs : List ℝ}

theorem residue_bounds (hx : 0 ≤ x) (hx' : x ≤ 2*a) :
    0 ≤ residue a x ∧ residue a x ≤ a := by
  unfold residue
  split <;> constructor <;> linarith

theorem circle_sum (hx : 0 ≤ x) (hx' : x ≤ 2*a) (hy : 0 ≤ y) (hy' : y ≤ 2*a)
    (hr : residue a x ∈ xs) (hs : residue a y ∈ xs) :
    weighted (bands xs 0 a) (fun t => (d .cut (cutLabel a x t) (cutLabel a y t) : ℝ)) =
      circleDist a x y := by
  obtain ⟨hx0,hx1⟩ := residue_bounds hx hx'
  obtain ⟨hy0,hy1⟩ := residue_bounds hy hy'
  unfold cutLabel
  rw [dispatch_sum _ _ _ _ _ hr hs hx0 hy0 hx1 hy1]
  unfold residue circleDist
  by_cases h1 : x ≤ a <;> by_cases h2 : y ≤ a <;>
    simp [h1, h2, d, min_def, abs_eq_max_neg, max_def] <;> split_ifs <;> linarith

/-- D = 2m. The three branch labels are 4,5,6 and the two poles 0,2. -/
def depth (m x : ℝ) := min x (2*m-x)
def pole (m x : ℝ) : Nat := if x ≤ m then 0 else 2
def armLabel (m : ℝ) (i : Fin 3) (x : ℝ) := dispatch (depth m x) (4+i.val) (pole m x)

theorem depth_bounds (hx : 0 ≤ x) (hx' : x ≤ 2*m) : 0 ≤ depth m x ∧ depth m x ≤ m := by
  unfold depth
  rw [min_def]
  split <;> constructor <;> linarith

private theorem branch_d (i j : Fin 3) :
    (d .k23 (4+i.val) (4+j.val) : ℝ) = if i = j then 0 else 2 := by
  have hi : ¬ 4 + i.val < 4 := by omega
  have hj : ¬ 4 + j.val < 4 := by omega
  by_cases h : i = j
  · subst j; simp [d]
  have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp [d, hi, hj, h, hn]

private theorem branch_pole (i : Fin 3) (m x : ℝ) :
    (d .k23 (4+i.val) (pole m x) : ℝ) = 1 ∧
    (d .k23 (pole m x) (4+i.val) : ℝ) = 1 := by
  have hi : ¬ 4 + i.val < 4 := by omega
  have h0 : 4+i.val ≠ 0 := by omega
  have h2 : 4+i.val ≠ 2 := by omega
  unfold pole
  split <;> simp [d, hi, h2, Ne.symm h0, Ne.symm h2]

theorem equal_arm_sum (i j : Fin 3) (hx : 0 ≤ x) (hx' : x ≤ 2*m) (hy : 0 ≤ y)
    (hy' : y ≤ 2*m) (hr : depth m x ∈ xs) (hs : depth m y ∈ xs) :
    weighted (bands xs 0 m) (fun t => (d .k23 (armLabel m i x t) (armLabel m j y t) : ℝ)) =
      if i = j then |x-y| else min (x+y) (2*(2*m) - x - y) := by
  obtain ⟨hx0,hx1⟩ := depth_bounds hx hx'
  obtain ⟨hy0,hy1⟩ := depth_bounds hy hy'
  unfold armLabel
  rw [dispatch_sum _ _ _ _ _ hr hs hx0 hy0 hx1 hy1, branch_d,
    (branch_pole i m y).1, (branch_pole j m x).2]
  have hl : x ≤ m → depth m x = x := fun h => min_eq_left (by linarith)
  have hr' : ¬x ≤ m → depth m x = 2*m-x := fun h => min_eq_right (by linarith)
  have hu : y ≤ m → depth m y = y := fun h => min_eq_left (by linarith)
  have hv : ¬y ≤ m → depth m y = 2*m-y := fun h => min_eq_right (by linarith)
  by_cases h1 : x ≤ m <;> by_cases h2 : y ≤ m <;> by_cases h3 : i = j <;>
    simp [h1, h2, h3, hl, hr', hu, hv, pole, d, min_def, abs_eq_max_neg, max_def] <;>
    split_ifs <;> linarith

end
end K33e.Wheel.Theta
