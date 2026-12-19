import K33e.Wheel.WheelProfile

/-! Split each pair of opposite spoke lengths into capped lengths and
a common excess. The origin minimizes the excess. Its value there is a
constant hub cut, and the remainder is zero at both ends of the grid. -/
namespace K33e.Wheel.Profile
noncomputable section

private def excess (u v m : ℝ) := max 0 ((u+v-m)/2)

private theorem excess_lip (u v w z m t : ℝ) (h : |u-w| ≤ t) (k : |v-z| ≤ t) :
    |(u-excess u v m) - (w-excess w z m)| + |excess u v m - excess w z m| ≤ t := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  obtain ⟨k₁, k₂⟩ := abs_le.mp k
  have e : |u-w-2*(excess u v m - excess w z m)| ≤ t := by
    rw [abs_le]
    unfold excess
    rw [max_def, max_def]
    split_ifs <;> constructor <;> linarith
  obtain ⟨e₁, e₂⟩ := abs_le.mp e
  rw [le_sub_iff_add_le.symm, abs_le]
  rcases le_total (excess u v m) (excess w z m) with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    constructor <;> linarith

private def capped (F : Bool → ℝ → ℝ) (m : ℝ) : Data where
  m := m
  t := id
  p i x := F i x - excess (F false x) (F true x) m
  g x := excess (F false x) (F true x) m - excess (F false 0) (F true 0) m

private theorem excess_pos (u v m : ℝ) (h : 0 < excess u v m) :
    (u - excess u v m) + (v - excess u v m) = m := by
  unfold excess at *
  rw [max_def] at h ⊢
  split at h <;> split <;> linarith

private theorem excess_comm (F : Bool → ℝ → ℝ) (m : ℝ) (x : ℝ) (i : Bool) :
    excess (F false x) (F true x) m = excess (F i x) (F (!i) x) m := by
  cases i
  · rfl
  · simp [excess, add_comm]

theorem normalize {V : Type} {m : ℝ} {t p : V → ℝ} (vs : List V) (X : Grid)
    (F : Bool → ℝ → ℝ) (f : V → Vertex) (last : X.last = m)
    (mem : ∀ x ∈ vs, (f x).2 ∈ X.pts) (wrap : ∀ i, F i m = F (!i) 0)
    (lip : ∀ i, ∀ x ∈ X.pts, ∀ y ∈ X.pts, x ≤ y → |F i x - F i y| ≤ y-x)
    (least : ∀ x ∈ X.pts, F false 0 + F true 0 ≤ F false x + F true x)
    (rad : ∀ x ∈ vs, F (f x).1 (f x).2 = p x)
    (arc : ∀ x ∈ vs, ∀ y ∈ vs,
      (if (f x).1 = (f y).1 then |(f x).2 - (f y).2| else m - |(f x).2 - (f y).2|) =
        Theta.circleDist m (t x) (t y))
    (nonneg : ∀ i, ∀ x ∈ X.pts, 0 ≤ F i x) :
    Nonempty (Projection vs m t p) := by
  let A := capped F m
  let g x := excess (F false x) (F true x) m
  have pos (x) : 0 ≤ g x := le_max_left _ _
  have ends : g X.last = g 0 := by
    simp [g, last, wrap, excess, add_comm]
  have sat (x) (i : Bool) (hx : 0 < g x) : A.p i x + A.p (!i) x = A.m := by
    change F i x - g x + (F (!i) x - g x) = m
    unfold g at *
    rw [excess_comm F m x i] at hx ⊢
    exact excess_pos _ _ _ hx
  have good : Good X A := by
    refine ⟨rfl, last, ?_, sub_self _, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change F i X.last - g X.last = F (!i) 0 - g 0
      rw [ends, last, wrap]
    · change g X.last - g 0 = 0
      rw [ends, sub_self]
    · intro x hx
      apply sub_nonneg.mpr
      exact max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right (least x hx) _)
        (by norm_num))
    · intro x _ i
      change F i x - g x + (F (!i) x - g x) ≤ m
      have bound : (F i x + F (!i) x - m)/2 ≤ g x := by
        unfold g
        rw [excess_comm F m x i]
        exact le_max_right _ _
      linarith only [bound]
    · intro x _ h i
      exact sat x i ((pos _).trans_lt (sub_pos.mp h))
    · intro x hx y hy le i
      change |F i x - g x - (F i y - g y)| + |g x - g 0 - (g y - g 0)| ≤ y-x
      rw [sub_sub_sub_cancel_right]
      unfold g
      rw [excess_comm F m x i, excess_comm F m y i]
      exact excess_lip _ _ _ _ _ _ (lip i _ hx _ hy le) (lip (!i) _ hx _ hy le)
  have positive (x) (hx : x ∈ X.pts) (i : Bool) : 0 ≤ A.p i x := by
    have hl := lip i _ X.start_mem x hx (X.within _ hx).1
    have hr := lip (!i) x hx _ X.last_mem (X.within _ hx).2
    rw [last, wrap, Bool.not_not] at hr
    have z := (abs_le.mp hl).2
    have z' := (abs_le.mp hr).2
    apply sub_nonneg.mpr
    rw [excess_comm F m x i]
    exact max_le (nonneg i x hx) (by linarith only [z,z'])
  refine ⟨⟨X, A, good, positive, f, mem, g 0, pos _, ?_, ?_⟩⟩
  · intro x hx
    change F (f x).1 (f x).2 - g (f x).2 + (g (f x).2 - g 0) + g 0 = p x
    linarith only [rad x hx]
  · intro x hx y hy
    have ax : A.arc (f x) (f y) = Theta.circleDist m (t x) (t y) := arc x hx y hy
    rw [← ax, Data.dist]
    have px : A.p (f x).1 (f x).2 = p x - g (f x).2 := by
      change F (f x).1 (f x).2 - g (f x).2 = _
      rw [rad x hx]
    have py : A.p (f y).1 (f y).2 = p y - g (f y).2 := by
      change F (f y).1 (f y).2 - g (f y).2 = _
      rw [rad y hy]
    have active : 0 < g (f x).2 ∨ 0 < g (f y).2 →
        A.arc (f x) (f y) ≤ A.p (f x).1 (f x).2 + A.p (f y).1 (f y).2 := by
      rintro (h|h)
      · exact good.saturated (mem x hx) (mem y hy) (sat _ _ h)
      · rw [Data.arc_symm, add_comm]
        exact good.saturated (mem y hy) (mem x hx) (sat _ _ h)
    by_cases h : 0 < g (f x).2 ∨ 0 < g (f y).2
    · have l := active h
      rw [min_eq_left l, min_eq_left]
      linarith only [l, px, py, pos (f x).2, pos (f y).2]
    · obtain ⟨nx, ny⟩ := not_or.mp h
      rw [px, py, le_antisymm (not_lt.mp nx) (pos _), le_antisymm (not_lt.mp ny) (pos _),
        sub_zero, sub_zero]

end
end K33e.Wheel.Profile
