import K33e.Wheel.WheelProfile

/-!
# Pulling a grid decomposition back to the vertices of a wheel

A projection records any common radial length removed from all spokes.
Restore it by one cut separating the hub from the rim. Omit this cut
when the common length is zero.
-/

noncomputable section
namespace K33e.Wheel.Profile
open scoped Classical

variable {V W : Type}

private def relabel (f : V → W) (z : Term W ℝ) : Term V ℝ :=
  ⟨z.cost, z.kind, z.label ∘ f⟩

private theorem relabel_dist (f : V → W) (ts : List (Term W ℝ)) (x y : V) :
    sumDist (ts.map (relabel f)) x y = sumDist ts (f x) (f y) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, sumDist, sumDist, blend, blend, ih]
    rfl

private theorem relabel_pure {h : V} {f : V → Option Vertex} (hub : f h = none)
    (rim : ∀ x, x ≠ h → f x ≠ none) {z : Term (Option Vertex) ℝ}
    (ok : PureTerm none z) : PureTerm h (relabel f z) := by
  refine ⟨ok.1, ?_⟩
  rcases ok.2 with ⟨kind,base,labels⟩ | ⟨kind,base,labels⟩
  · exact .inl ⟨kind, (congrArg z.label hub).trans base, fun x => labels _⟩
  · exact .inr ⟨kind, (congrArg z.label hub).trans base, fun x hx => labels _ (rim x hx)⟩

private theorem dist_symm (ts : List (Term V ℝ)) (x y : V) :
    sumDist ts x y = sumDist ts y x := by
  have sym (a : Atom) (i j : ℕ) : d a i j = d a j i := by
    cases a <;> simp only [d] <;> split_ifs <;> grind only
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumDist, blend, ih, distance]
    rw [sym]

private theorem dist_diag (ts : List (Term V ℝ)) (x : V) : sumDist ts x x = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [sumDist, blend, ih, distance]
    cases t.kind <;> simp [d]

private def extraCut (h : V) (a : ℝ) : List (Term V ℝ) :=
  if 0 < a then [⟨a, .cut, fun x => if x = h then 0 else 1⟩] else []

private theorem extra_pure (h : V) (a : ℝ) : ∀ z ∈ extraCut h a, PureTerm h z := by
  intro z hz
  unfold extraCut at hz
  split at hz
  · rename_i ha
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨ha, .inl ⟨rfl, by simp, ?_⟩⟩
    intro x
    change (if x = h then 0 else 1 : ℕ) ≤ 1
    split <;> decide
  · contradiction

private theorem extra_rad {h x : V} {a : ℝ} (ha : 0 ≤ a) (hx : x ≠ h) :
    sumDist (extraCut h a) x h = a := by
  by_cases pos : 0 < a
  · simp [extraCut, pos, sumDist, blend, distance, hx, d]
  · have zero := le_antisymm (le_of_not_gt pos) ha
    simp [extraCut, zero, sumDist]

private theorem extra_rim {h x y : V} (a : ℝ) (hx : x ≠ h) (hy : y ≠ h) :
    sumDist (extraCut h a) x y = 0 := by
  unfold extraCut
  split <;> simp [sumDist, blend, distance, hx, hy, d]

theorem Projection.pullback {h : V} {vs : List V} {m : ℝ} {t p : V → ℝ} {D : V → V → ℝ}
    (P : Projection vs m t p) (dc : Decomposes P.X P.A)
    (cover : ∀ x, x ≠ h → x ∈ vs) (metric : Protection.Metric D)
    (rad : ∀ x, p x = D x h)
    (dist : ∀ x y, x ≠ h → y ≠ h →
      D x y = min (Theta.circleDist m (t x) (t y)) (p x+p y)) :
    ∃ ts : List (Term V ℝ), (∀ z ∈ ts, PureTerm h z) ∧ D = sumDist ts := by
  obtain ⟨ts, valid, radius, pair⟩ := dc
  let f (x : V) := if x = h then none else some (P.f x)
  have hub : f h = none := if_pos rfl
  have rim : ∀ x, x ≠ h → f x ≠ none := fun x hx => by simp [f, hx]
  let us := ts.map (relabel f) ++ extraCut h P.extra
  have spoke (x : V) (hx : x ≠ h) : D x h = sumDist us x h := by
    have mem := cover x hx
    rw [← rad, ← P.rad x mem]
    unfold us
    rw [Theta.sum_append, relabel_dist, extra_rad P.extra_nonneg hx, hub,
      show f x = some (P.f x) from if_neg hx, radius _ (P.mem x mem)]
  refine ⟨us, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact relabel_pure hub rim (valid w hw)
    · exact extra_pure _ _ z hz
  · funext x y
    by_cases hx : x = h
    · subst x
      by_cases hy : y = h
      · subst y; rw [metric.diag, dist_diag]
      · rw [metric.sym, dist_symm]; exact spoke y hy
    by_cases hy : y = h
    · subst y; exact spoke x hx
    have xm := cover x hx
    have ym := cover y hy
    unfold us
    rw [Theta.sum_append, relabel_dist, extra_rim _ hx hy, add_zero,
      show f x = some (P.f x) from if_neg hx, show f y = some (P.f y) from if_neg hy,
      pair _ (P.mem x xm) _ (P.mem y ym), P.dist x xm y ym, dist x y hx hy]

end K33e.Wheel.Profile
