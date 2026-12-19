import K33e.Protocol.Replay
import K33e.Weights.Geodesic

/-! Triangle-to-star replacement. The star metric on Option V agrees
with d on every old pair. The arms are tight even at length zero. -/
namespace K33e.Star
noncomputable section
open K33e.Protocol

variable {V : Type} {G : Graph V} {a b c x y : V} {d : V → V → ℝ}

def tip (a b c x : V) := x = a ∨ x = b ∨ x = c

/-- Remove the sides and retain all old edges outside the triangle. -/
def graph (G : Graph V) (a b c : V) : Graph (Option V)
  | none, none => False
  | none, some x | some x, none => tip a b c x
  | some x, some y => G x y ∧ ¬ (tip a b c x ∧ tip a b c y)

theorem graph_sym (h : Undirected G) : Undirected (graph G a b c) := by
  rintro (_|x) (_|y) e
  · exact e
  · exact e
  · exact e
  · exact ⟨h e.1, fun p => e.2 p.symm⟩

theorem graph_loopless (h : Loopless G) : Loopless (graph G a b c) := by
  rintro (_|x) e
  · exact e
  · exact h _ e.1

def arm (d : V → V → ℝ) (a b c : V) := (d a b + d a c - d b c) / 2

def radius (d : V → V → ℝ) (a b c x : V) :=
  min (d x a + arm d a b c) (min (d x b + arm d b a c) (d x c + arm d c a b))

def distance (d : V → V → ℝ) (a b c : V) : Option V → Option V → ℝ
  | none, none => 0
  | none, some x | some x, none => radius d a b c x
  | some x, some y => d x y

theorem arm_nonneg (m : Protection.Metric d) (a b c : V) : 0 ≤ arm d a b c := by
  unfold arm
  linarith only [m.tri b c a, m.sym b a]

theorem arms (m : Protection.Metric d) (a b c : V) :
    arm d a b c + arm d b a c = d a b ∧
    arm d a b c + arm d c a b = d a c ∧
    arm d b a c + arm d c a b = d b c := by
  unfold arm
  constructor
  · linarith only [m.sym b a]
  constructor <;> linarith only [m.sym b a, m.sym c a, m.sym c b]

theorem radius_tips (m : Protection.Metric d) (a b c : V) :
    radius d a b c a = arm d a b c ∧ radius d a b c b = arm d b a c ∧
      radius d a b c c = arm d c a b := by
  obtain ⟨ab, ac, bc⟩ := arms m a b c
  have na := arm_nonneg m a b c
  have nb := arm_nonneg m b a c
  have nc := arm_nonneg m c a b
  unfold radius
  simp only [m.diag, zero_add, m.sym b a, m.sym c a, m.sym c b]
  refine ⟨min_eq_left (le_min ?_ ?_), ?_, ?_⟩
  · linarith only [ab, nb]
  · linarith only [ac, nc]
  · rw [min_eq_left (by linarith only [bc, nc] : arm d b a c ≤ d b c + arm d c a b)]
    exact min_eq_right (by linarith only [ab, na])
  · rw [min_eq_right (by linarith only [bc, nb] : arm d c a b ≤ d b c + arm d b a c)]
    exact min_eq_right (by linarith only [ac, na])

theorem radius_nonneg (m : Protection.Metric d) (a b c x : V) : 0 ≤ radius d a b c x :=
  le_min (add_nonneg (m.nonneg _ _) (arm_nonneg m _ _ _))
    (le_min (add_nonneg (m.nonneg _ _) (arm_nonneg m _ _ _))
      (add_nonneg (m.nonneg _ _) (arm_nonneg m _ _ _)))

theorem sides (m : Protection.Metric d) (px : tip a b c x) (py : tip a b c y)
    (ne : x ≠ y) : radius d a b c x + radius d a b c y = d x y := by
  obtain ⟨ab, ac, bc⟩ := arms m a b c
  obtain ⟨ra, rb, rc⟩ := radius_tips m a b c
  rcases px with rfl|rfl|rfl <;> rcases py with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | linarith only [ab, ac, bc, ra, rb, rc, m.sym x y]

theorem radius_via (m : Protection.Metric d) (x : V) (p : tip a b c y) :
    radius d a b c x ≤ d x y + radius d a b c y := by
  obtain ⟨ra, rb, rc⟩ := radius_tips m a b c
  rcases p with e|e|e
  · rw [e, ra]
    exact min_le_left _ _
  · rw [e, rb]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [e, rc]
    exact (min_le_right _ _).trans (min_le_right _ _)

theorem radius_via_some (m : Protection.Metric d) (a b c x : V) :
    ∃ z, tip a b c z ∧ radius d a b c x = d x z + radius d a b c z := by
  obtain ⟨ra, rb, rc⟩ := radius_tips m a b c
  rcases min_choice (d x a + arm d a b c) (min (d x b + arm d b a c) (d x c + arm d c a b)) with h|h
  · exact ⟨a, .inl rfl, by rw [ra]; exact h⟩
  rcases min_choice (d x b + arm d b a c) (d x c + arm d c a b) with e|e
  · exact ⟨b, .inr (.inl rfl), by rw [rb]; exact h.trans e⟩
  · exact ⟨c, .inr (.inr rfl), by rw [rc]; exact h.trans e⟩

theorem radius_tri (m : Protection.Metric d) (a b c x y : V) :
    radius d a b c x ≤ d x y + radius d a b c y := by
  obtain ⟨z, hz, eq⟩ := radius_via_some m a b c y
  linarith only [eq, m.tri x z y, radius_via m x hz]

theorem via_center (m : Protection.Metric d) (a b c x y : V) :
    d x y ≤ radius d a b c x + radius d a b c y := by
  obtain ⟨s, hs, es⟩ := radius_via_some m a b c x
  obtain ⟨t, ht, et⟩ := radius_via_some m a b c y
  have h : d s t ≤ radius d a b c s + radius d a b c t := by
    by_cases n : s = t
    · subst t
      rw [m.diag]
      exact add_nonneg (radius_nonneg m _ _ _ _) (radius_nonneg m _ _ _ _)
    · exact (sides m hs ht n).symm.le
  linarith only [h, es, et, m.tri x y s, m.tri s y t, m.sym t y]

theorem metric (m : Protection.Metric d) (a b c : V) : Protection.Metric (distance d a b c) := by
  constructor
  · rintro (_|x) (_|y)
    · exact le_refl _
    · exact radius_nonneg m _ _ _ _
    · exact radius_nonneg m _ _ _ _
    · exact m.nonneg _ _
  · rintro (_|x)
    · rfl
    · exact m.diag _
  · rintro (_|x) (_|y) <;> first | rfl | exact m.sym _ _
  · rintro (_|x) (_|y) (_|z) <;> simp only [distance, zero_add, add_zero, le_refl]
    · exact add_nonneg (radius_nonneg m _ _ _ _) (radius_nonneg m _ _ _ _)
    · rw [add_comm, m.sym z y]
      exact radius_tri m _ _ _ _ _
    · exact radius_tri m _ _ _ _ _
    · exact via_center m _ _ _ _ _
    · exact m.tri _ _ _

private theorem concat {z : V} (m : Protection.Metric d) (p : Geodesic d G x y)
    (q : Geodesic d G y z) (eq : d x z = d x y + d y z) : Geodesic d G x z := by
  induction p with
  | stay => exact q
  | @step s t y e _ len ih =>
    have tail : d t z = d t y + d y z := by
      linarith only [eq, len, m.tri t z y, m.tri s z t]
    exact .step e (ih q tail) (by linarith only [eq, len, tail])

theorem old_geodesic (m : Protection.Metric d) (a b c : V) (p : Geodesic d G x y) :
    Geodesic (distance d a b c) (graph G a b c) (some x) (some y) := by
  induction p with
  | stay => exact .stay _
  | @step x t y e _ eq ih =>
    apply concat (x := some x) (metric m a b c) _ ih eq
    by_cases hxt : x = t
    · subst t; exact .stay _
    by_cases mid : tip a b c x ∧ tip a b c t
    · apply Geodesic.step (z := none) mid.1
      · exact .step (z := some t) mid.2 (.stay _) (by simp [distance, m.diag])
      · exact (sides m mid.1 mid.2 hxt).symm
    exact .step (z := some t) ⟨e, mid⟩ (.stay _) (by simp [distance, m.diag])

theorem intrinsic (m : Protection.Metric d) (geo : Intrinsic d G) (a b c : V) :
    Intrinsic (distance d a b c) (graph G a b c) := by
  rintro (_|x) (_|y)
  · exact .stay _
  · obtain ⟨z, hz, h⟩ := radius_via_some m a b c y
    rw [m.sym y z, add_comm] at h
    exact .step (z := some z) hz (old_geodesic m a b c (geo z y)) h
  · obtain ⟨z, hz, h⟩ := radius_via_some m a b c x
    exact concat (metric m a b c) (old_geodesic m a b c (geo x z))
      (.step (z := none) hz (.stay _) (by simp [distance])) h
  · exact old_geodesic m a b c (geo x y)

/-- The ordered route has either zero, one or two transmissions. -/
theorem replacement (m : Protection.Metric d) (a b c : V) (e : G x y) :
    ∃ path, Relay (graph G a b c) (distance d a b c) (some x) (some y) path (d x y) := by
  by_cases same : x = y
  · subst y
    rw [m.diag]
    exact ⟨[], .stay _⟩
  by_cases mid : tip a b c x ∧ tip a b c y
  · rw [← sides m mid.1 mid.2 same]
    exact ⟨[none, some y], .step (y := none) mid.1 (Relay.direct _ mid.2)⟩
  exact ⟨[some y], Relay.direct _ ⟨e, mid⟩⟩

theorem priceBound (m : Protection.Metric d)
    (star : PriceBound (graph G a b c) (distance d a b c)) : PriceBound G d :=
  star.pull some (fun _ _ e => replacement m a b c e)

end
end K33e.Star
