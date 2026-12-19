import K33e.Graph.WheelOrder

/-! Compress a rim with at least five vertices into five consecutive
nonempty sectors, keeping two specified pairs separated. The two pairs
may overlap. -/
namespace K33e

structure Sectors (k : Nat) (t : Nat → Fin 6) : Prop where
  bound : ∀ i, t i ≠ 5
  mono : ∀ ⦃i j⦄, i ≤ j → (t i).val ≤ (t j).val
  full : ∀ x, x ≠ 5 → ∃ i, i < k ∧ t i = x
  start : t 0 = 0
  last : t (k-1) = 4
  step : ∀ x y : Fin 6, x.val + 1 = y.val → y ≠ 5 →
    ∃ n, n + 1 < k ∧ t n = x ∧ t (n+1) = y

private def sector (a b c d n : Nat) : Fin 6 :=
  if n < a then 0 else if n < b then 1 else if n < c then 2 else if n < d then 3 else 4

private theorem sector_mono (a b c d i j : Nat) (le : i ≤ j) :
    (sector a b c d i).val ≤ (sector a b c d j).val := by
  unfold sector
  split <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

private theorem sectorData {a b c d k : Nat}
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) (hk : d < k) :
    Sectors k (sector a b c d) ∧ ∀ i j, i ≠ j →
      (max i j = a ∨ max i j = b ∨ max i j = c ∨ max i j = d) →
      sector a b c d i ≠ sector a b c d j := by
  let t := sector a b c d
  have z : t 0 = 0 := by simp [t, sector, ha]
  have p : t a = 1 := by simp [t, sector, hb]
  have q : t b = 2 := by simp [t, sector, hc, Nat.not_lt.mpr (Nat.le_of_lt hb)]
  have r : t c = 3 := by
    simp [t, sector, hd, show ¬ c < a by omega, show ¬ c < b by omega]
  have s : t d = 4 := by
    simp [t, sector, show ¬ d < a by omega, show ¬ d < b by omega, show ¬ d < c by omega]
  have p' : t (a-1) = 0 := by simp [t, sector, show a-1 < a by omega]
  have q' : t (b-1) = 1 := by
    simp [t, sector, show b-1 < b by omega, show ¬ b-1 < a by omega]
  have r' : t (c-1) = 2 := by
    simp [t, sector, show c-1 < c by omega, show ¬ c-1 < b by omega, show ¬ c-1 < a by omega]
  have s' : t (d-1) = 3 := by
    simp [t, sector, show d-1 < d by omega, show ¬ d-1 < c by omega,
      show ¬ d-1 < b by omega, show ¬ d-1 < a by omega]
  have mono : ∀ i j, i ≤ j → (t i).val ≤ (t j).val := sector_mono _ _ _ _
  constructor
  · constructor
    · intro i; unfold sector
      split <;> try decide
      split <;> try decide
      split <;> try decide
      split <;> decide
    · exact fun i j le => mono i j le
    · intro x h
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega)
        with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by omega, z⟩
      · exact ⟨a, by omega, p⟩
      · exact ⟨b, by omega, q⟩
      · exact ⟨c, by omega, r⟩
      · exact ⟨d, hk, s⟩
    · exact z
    · simp [sector, show ¬ k-1 < a by omega, show ¬ k-1 < b by omega,
        show ¬ k-1 < c by omega, show ¬ k-1 < d by omega]
    · intro x y adj h
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl
      · exact ⟨a-1, by omega, p', by rw [show a-1+1 = a by omega, show y = 1 by omega]; exact p⟩
      · exact ⟨b-1, by omega, q', by rw [show b-1+1 = b by omega, show y = 2 by omega]; exact q⟩
      · exact ⟨c-1, by omega, r', by rw [show c-1+1 = c by omega, show y = 3 by omega]; exact r⟩
      · exact ⟨d-1, by omega, s', by rw [show d-1+1 = d by omega, show y = 4 by omega]; exact s⟩
  · have sep : ∀ i j, i < j → (j = a ∨ j = b ∨ j = c ∨ j = d) → t i ≠ t j := by
      intro i j lt e
      have order := mono i (j-1) (by omega)
      rcases e with rfl | rfl | rfl | rfl <;> omega
    intro i j ne cuts
    by_cases h : i < j
    · exact sep i j h (by simpa [Nat.max_eq_right (Nat.le_of_lt h)] using cuts)
    · exact Ne.symm (sep j i (by omega) (by simpa [Nat.max_eq_left (by omega : j ≤ i)] using cuts))

private theorem chooseCuts (k x y : Nat) (size : 5 ≤ k)
    (hx : 0 < x ∧ x < k) (hy : 0 < y ∧ y < k) :
    ∃ a b c d, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < k ∧
    (x = a ∨ x = b ∨ x = c ∨ x = d) ∧ (y = a ∨ y = b ∨ y = c ∨ y = d) := by
  by_cases low : max x y ≤ 4
  · exact ⟨1, 2, 3, 4, by omega⟩
  by_cases few : min x y ≤ 3 ∨ x = y
  · exact ⟨1, 2, 3, max x y, by omega⟩
  exact ⟨1, 2, min x y, max x y, by omega⟩

theorem fiveSectors {k i j u v : Nat} (size : 5 ≤ k)
    (li : i < k) (lj : j < k) (ij : i ≠ j) (lu : u < k) (lv : v < k) (uv : u ≠ v) :
    ∃ t, Sectors k t ∧ t i ≠ t j ∧ t u ≠ t v := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hk, x, y⟩ := chooseCuts k (max i j) (max u v)
    size (by omega) (by omega)
  obtain ⟨s, sep⟩ := sectorData ha hb hc hd hk
  exact ⟨_, s, sep _ _ ij x, sep _ _ uv y⟩

end K33e
