import K33e.Routing.Farkas

/-!
# Path LP and its dual

Each column is a (session, path) pair. A capacity inequality contributes
a nonnegative price, and the two signs of each demand equality give an
unrestricted session reward. Fourier–Motzkin elimination therefore gives
either a routing or a strict price gap.
-/

namespace K33e.LP

open Lean.Grind

variable {R X Y I E P : Type} [Field R]

def nonneg [LE R] (xs : List X) (w : X → R) : Prop :=
  ∀ x ∈ xs, 0 ≤ w x

def incidence (uses : P → E → Bool) (p : P) (e : E) : R :=
  if uses p e then 1 else 0

/-- Each path carries a nonnegative flow. Its contribution to the edge
load is the same in either direction. -/
def path_feasible [LE R] (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R) : Prop :=
  ∃ flow : I → P → R,
    (∀ i ∈ sessions, nonneg (paths i) (flow i)) ∧
    (∀ i ∈ sessions, bill (paths i) (fun _ => 1) (flow i) = rate i) ∧
    (∀ e ∈ edges, bill sessions (fun _ => 1)
      (fun i => bill (paths i) (fun p => incidence uses p e) (flow i)) ≤ cap e)

private theorem bill_zero (xs : List X) (f : X → R) : bill xs (fun _ => 0) f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [bill, Semiring.zero_mul, ih, Semiring.add_zero]

theorem bill_comm (xs : List X) (w f : X → R) : bill xs w f = bill xs f w := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [bill, bill, ih, CommSemiring.mul_comm (w x)]

private theorem bill_minus (xs : List X) (w f : X → R) :
    bill xs (fun x => -w x) f = -bill xs w f := by
  induction xs with
  | nil => simp only [bill]; grind only
  | cons x xs ih => simp only [bill, ih]; grind only

private theorem bill_sub (xs : List X) (u v f : X → R) :
    bill xs (fun x => u x - v x) f = bill xs u f - bill xs v f := by
  induction xs with
  | nil => simp only [bill]; grind only
  | cons x xs ih => simp only [bill, ih]; grind only

private theorem bill_const (xs : List X) (c : R) (f : X → R) :
    bill xs (fun _ => c) f = c * bill xs (fun _ => 1) f := by
  induction xs with
  | nil => rw [bill, bill, Semiring.mul_zero]
  | cons x xs ih => rw [bill, bill, ih]; grind only

private theorem bill_append (xs ys : List X) (w f : X → R) :
    bill (xs ++ ys) w f = bill xs w f + bill ys w f := by
  induction xs with
  | nil => simp only [List.nil_append, bill]; grind only
  | cons x xs ih => simp only [List.cons_append, bill, ih, Semiring.add_assoc]

private theorem bill_add_scaled (xs : List X) (w u v : X → R) (c : R) :
    bill xs w (fun i => u i * c + v i) = bill xs w u * c + bill xs w v := by
  induction xs with
  | nil => simp only [bill]; grind only
  | cons x xs ih => simp only [bill, ih]; grind only

/-- Swap finite sums without any distinctness hypothesis. -/
theorem bill_transpose (xs : List X) (ys : List Y) (w : Y → R)
    (mat : X → Y → R) (f : X → R) :
    bill xs (fun x => bill ys w (mat x)) f =
    bill ys w (fun y => bill xs (fun x => mat x y) f) := by
  induction xs with
  | nil => simp only [bill]; rw [bill_comm, bill_zero]
  | cons x xs ih =>
    simp only [bill, ih]
    rw [bill_add_scaled ys w (mat x) (fun y => bill xs (fun i => mat i y) f) (f x)]

private def columns (sessions : List I) (paths : I → List P) : List (I × P) :=
  sessions.flatMap fun i => (paths i).map fun p => (i,p)

private theorem mem_columns (sessions : List I) (paths : I → List P) (i : I) (p : P) :
    (i,p) ∈ columns sessions paths ↔ i ∈ sessions ∧ p ∈ paths i := by
  simp [columns]

private theorem bill_columns (sessions : List I) (paths : I → List P) (u f : I × P → R) :
    bill (columns sessions paths) u f =
    bill sessions (fun _ => 1)
      (fun i => bill (paths i) (fun p => u (i,p)) (fun p => f (i,p))) := by
  induction sessions with
  | nil => rfl
  | cons i sessions ih =>
    change bill (((paths i).map fun p => (i,p)) ++ columns sessions paths) u f = _
    simp only [bill_append, ih, bill, Semiring.one_mul]
    congr 1
    induction paths i with
    | nil => rfl
    | cons p ps h => simp only [List.map_cons, bill, h]

private theorem bill_rewards (sessions : List I) (paths : I → List P)
    (reward : I → R) (f : I × P → R) :
    bill (columns sessions paths) (fun x => reward x.1) f =
    bill sessions reward
      (fun i => bill (paths i) (fun _ => 1) (fun p => f (i,p))) := by
  rw [bill_columns]
  induction sessions with
  | nil => rfl
  | cons i sessions ih =>
    simp only [bill, Semiring.one_mul, ih]
    rw [bill_const (paths i) (reward i)]

private abbrev Dual (E I R : Type) := (E → R) × (I → R)

private def routing_rows (sessions : List I) (edges : List E) (uses : P → E → Bool)
    (rate : I → R) (cap : E → R) : Rows R (I × P) (Dual E I R) where
  a := fun y x => bill edges y.1 (incidence uses x.2) - y.2 x.1
  b := fun y => bill edges y.1 cap - bill sessions y.2 rate
  mix := fun u y v z =>
    (fun e => u * y.1 e + v * z.1 e, fun i => u * y.2 i + v * z.2 i)
  mix_a := by
    intro u y v z x
    dsimp only
    rw [bill_linear edges _ y.1 z.1 _ u v (fun _ => rfl)]
    grind only
  mix_b := by
    intro u y v z
    dsimp only
    rw [bill_linear edges _ y.1 z.1 _ u v (fun _ => rfl),
        bill_linear sessions _ y.2 z.2 _ u v (fun _ => rfl)]
    grind only

private theorem pairing (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R) (f : I × P → R) (y : Dual E I R) :
    bill (columns sessions paths) ((routing_rows sessions edges uses rate cap).a y) f =
      bill edges y.1 (fun e => bill sessions (fun _ => 1)
        (fun i => bill (paths i) (fun p => incidence uses p e) (fun p => f (i,p)))) -
      bill sessions y.2 (fun i => bill (paths i) (fun _ => 1) (fun p => f (i,p))) := by
  simp only [routing_rows]
  rw [bill_sub, bill_rewards, bill_transpose (columns sessions paths) edges y.1 (fun x => incidence uses x.2) f]
  simp only [bill_columns]

private def unit [DecidableEq X] (x i : X) : R := if i = x then 1 else 0

private def seeds [DecidableEq E] [DecidableEq I] (sessions : List I) (edges : List E) :
    List (Dual E I R) :=
  edges.map (fun e => (unit e, fun _ => 0)) ++
  sessions.map (fun i => (fun _ => 0, unit i)) ++
  sessions.map (fun i => (fun _ => 0, fun j => -unit i j))

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Testing with a coordinate price recovers the corresponding scalar
inequality even when the coordinate occurs more than once. -/
private theorem of_unit_le [DecidableEq X] (xs : List X) (x : X) (l r : X → R)
    (hx : x ∈ xs) (hle : bill xs (unit x) l ≤ bill xs (unit x) r) :
    l x ≤ r x := by
  apply Classical.byContradiction
  intro h
  have hlt := LinearOrder.lt_of_not_le h
  have step : ∀ ys : List X, bill ys (unit x) r ≤ bill ys (unit x) l ∧
      (x ∈ ys → bill ys (unit x) r < bill ys (unit x) l) := by
    intro ys
    induction ys with
    | nil => exact ⟨Std.le_refl _, by simp⟩
    | cons y ys ih =>
      by_cases e : y = x
      · subst y
        simp only [bill, unit, if_true, Semiring.one_mul] at *
        grind only
      · have hne : x ≠ y := Ne.symm e
        simp only [bill, unit, if_neg e, Semiring.zero_mul, List.mem_cons,
          hne, false_or] at *
        grind only
  exact (Preorder.not_ge_of_lt ((step xs).2 hx)) hle

private theorem seeds_valid [DecidableEq E] [DecidableEq I] (sessions : List I)
    (edges : List E) : ∀ y ∈ seeds (R := R) sessions edges, nonneg edges y.1 := by
  intro y hy e _
  simp only [seeds, List.mem_append, List.mem_map] at hy
  rcases hy with (⟨e', _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · dsimp only [unit]
    split
    · exact OrderedRing.zero_le_one
    · exact Std.le_refl _
  · exact Std.le_refl _
  · exact Std.le_refl _

private theorem closed_prices (sessions : List I) (edges : List E) (uses : P → E → Bool)
    (rate : I → R) (cap : E → R) :
    (routing_rows sessions edges uses rate cap).Closed (fun y => nonneg edges y.1) := by
  intro u y v z hu hy hv hz e he
  have l := OrderedRing.mul_nonneg hu (hy e he)
  have r := OrderedRing.mul_nonneg hv (hz e he)
  dsimp only [routing_rows]
  grind only

private theorem of_primal [DecidableEq E] [DecidableEq I]
    (sessions : List I) (edges : List E) (paths : I → List P) (uses : P → E → Bool)
    (rate : I → R) (cap : E → R) (f : I × P → R) (hf : ∀ x, 0 ≤ f x)
    (rows : ∀ y ∈ seeds (R := R) sessions edges,
      bill (columns sessions paths) ((routing_rows sessions edges uses rate cap).a y) f ≤
      (routing_rows sessions edges uses rate cap).b y) :
    path_feasible sessions edges paths uses rate cap := by
  let load := fun e => bill sessions (fun _ => 1)
      (fun i => bill (paths i) (fun p => incidence uses p e) (fun p => f (i,p)))
  let delivered := fun i => bill (paths i) (fun _ => 1) (fun p => f (i,p))
  have h : ∀ y ∈ seeds (R := R) sessions edges,
      bill edges y.1 load - bill sessions y.2 delivered ≤
      bill edges y.1 cap - bill sessions y.2 rate := by
    intro y hy
    have row := rows y hy
    rw [pairing] at row
    exact row
  refine ⟨fun i p => f (i,p), fun i _ p _ => hf (i,p), ?_, ?_⟩
  · intro i hi
    have lo := h (fun _ => 0, unit i) (by
      simp only [seeds, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨i, hi, rfl⟩))
    have up := h (fun _ => 0, fun j => -unit i j) (by
      simp only [seeds, List.mem_append, List.mem_map]
      exact .inr ⟨i, hi, rfl⟩)
    simp only [bill_zero, bill_minus] at lo up
    exact Std.le_antisymm (of_unit_le sessions i delivered rate hi (by grind only))
      (of_unit_le sessions i rate delivered hi (by grind only))
  · intro e he
    have row := h (unit e, fun _ => 0) (by
      simp only [seeds, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨e, he, rfl⟩))
    simp only [bill_zero] at row
    exact of_unit_le edges e load cap he (by grind only)

/-- The finite path-flow alternative. The strict separating inequality
includes a free reward for each demand equality. -/
theorem path_farkas (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R) :
    path_feasible sessions edges paths uses rate cap ∨
    ∃ (price : E → R) (reward : I → R), nonneg edges price ∧
      (∀ i ∈ sessions, ∀ p ∈ paths i, reward i ≤ bill edges price (incidence uses p)) ∧
      bill edges price cap < bill sessions rate reward := by
  classical
  rcases (routing_rows sessions edges uses rate cap).alternative
      (columns sessions paths) (seeds sessions edges) _
      (closed_prices sessions edges uses rate cap) (seeds_valid sessions edges)
    with ⟨f, hf, h⟩ | ⟨y, hp, hcols, gap⟩
  · exact .inl (of_primal sessions edges paths uses rate cap f hf h)
  · refine .inr ⟨y.1, y.2, hp, ?_, ?_⟩
    · intro i hi p hpath
      exact OrderedAdd.sub_nonneg_iff.mp
        (hcols (i,p) ((mem_columns sessions paths i p).mpr ⟨hi, hpath⟩))
    · rw [bill_comm sessions]
      dsimp only [routing_rows] at gap
      grind only

theorem reward_bound (sessions : List I) (rate reward dist : I → R)
    (hr : nonneg sessions rate) (hd : ∀ i ∈ sessions, reward i ≤ dist i) :
    bill sessions rate reward ≤ bill sessions dist rate := by
  induction sessions with
  | nil => exact Std.le_refl _
  | cons i sessions ih =>
    simp only [bill]
    rw [CommSemiring.mul_comm (dist i)]
    exact OrderedAdd.add_le_add
      (OrderedRing.mul_le_mul_of_nonneg_left (hd i (by simp)) (hr i (by simp)))
      (ih (fun j hj => hr j (List.mem_cons_of_mem i hj))
          (fun j hj => hd j (List.mem_cons_of_mem i hj)))

/-- For sufficiency it is enough that each quoted distance is attained.
No lower bound on other path lengths is needed in this direction. -/
theorem path_routing (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R) (distance : (E → R) → I → R)
    (rates : nonneg sessions rate)
    (shortest : ∀ price, nonneg edges price → ∀ i ∈ sessions,
      ∃ p ∈ paths i, bill edges price (incidence uses p) = distance price i)
    (tested : ∀ price, nonneg edges price →
      bill sessions (distance price) rate ≤ bill edges price cap) :
    path_feasible sessions edges paths uses rate cap := by
  rcases path_farkas sessions edges paths uses rate cap with ok | ⟨price, reward, hp, valid, gap⟩
  · exact ok
  · have hr : ∀ i ∈ sessions, reward i ≤ distance price i := by
      intro i hi
      obtain ⟨p, h, e⟩ := shortest price hp i hi
      rw [← e]
      exact valid i hi p h
    exact False.elim ((Preorder.not_ge_of_lt gap)
      (Std.le_trans (reward_bound sessions rate reward _ rates hr) (tested price hp)))

theorem bill_nonneg (xs : List X) (w f : X → R)
    (hw : nonneg xs w) (hf : nonneg xs f) : 0 ≤ bill xs w f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have h := OrderedRing.mul_nonneg (hw x (by simp)) (hf x (by simp))
    have ht := ih (fun i hi => hw i (.tail x hi)) (fun i hi => hf i (.tail x hi))
    rw [bill]
    grind only

theorem bill_mono (xs : List X) (w f g : X → R)
    (hw : nonneg xs w) (h : ∀ x ∈ xs, f x ≤ g x) : bill xs w f ≤ bill xs w g := by
  rw [bill_comm xs w g]
  exact reward_bound xs w f g hw h

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem bill_ext (xs : List X) (w f g : X → R) (h : ∀ x ∈ xs, f x = g x) :
    bill xs w f = bill xs w g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [bill, h x (by simp), ih (fun i hi => h i (.tail x hi))]

theorem incidence_nonneg (uses : P → E → Bool) (p : P) (e : E) :
    0 ≤ incidence (R := R) uses p e := by
  unfold incidence
  split
  · exact OrderedRing.zero_le_one
  · exact Std.le_refl _

/-- Weak duality. Every feasible flow passes every nonnegative price
test with rewards bounded by all available path lengths. -/
theorem path_weak_duality (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R)
    (routed : path_feasible sessions edges paths uses rate cap)
    (price : E → R) (reward : I → R) (hp : nonneg edges price)
    (hr : ∀ i ∈ sessions, ∀ p ∈ paths i, reward i ≤ bill edges price (incidence uses p)) :
    bill sessions reward rate ≤ bill edges price cap := by
  obtain ⟨flow, pos, delivered, loads⟩ := routed
  let f := fun x : I × P => flow x.1 x.2
  let mat := routing_rows sessions edges uses rate cap
  have hf : nonneg (columns sessions paths) f := by
    rintro ⟨i,p⟩ h
    obtain ⟨hi, hpath⟩ := (mem_columns sessions paths i p).mp h
    exact pos i hi p hpath
  have hw : nonneg (columns sessions paths) (mat.a (price,reward)) := by
    rintro ⟨i,p⟩ h
    obtain ⟨hi, hpath⟩ := (mem_columns sessions paths i p).mp h
    exact OrderedAdd.sub_nonneg_iff.mpr (hr i hi p hpath)
  have gap := bill_nonneg _ _ _ hw hf
  unfold mat at gap
  rw [pairing] at gap
  have d := bill_ext sessions reward _ rate delivered
  rw [← d]
  exact Std.le_trans (OrderedAdd.sub_nonneg_iff.mp gap) (bill_mono edges price _ cap hp loads)

omit [Field R] [OrderedRing R] in
/-- A finite nonempty list contains an entry of minimum cost. -/
private theorem least_cost (xs : List X) (cost : X → R) (h : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, cost x ≤ cost y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨x, by simp, by simp; exact Std.le_refl _⟩
    obtain ⟨z, hz, low⟩ := ih e
    by_cases hx : cost x ≤ cost z
    · refine ⟨x, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Std.le_refl _
      · exact Std.le_trans hx (low y hy)
    · refine ⟨z, .tail x hz, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Preorder.le_of_lt (LinearOrder.lt_of_not_le hx)
      · exact low y hy

/-- The value at an empty path list is a dummy zero. All uses as the
minimum cost are justified by an actual path. -/
noncomputable def minCost (edges : List E) (ps : List P) (uses : P → E → Bool)
    (price : E → R) : R := by
  classical
  let cost := fun p => bill edges price (incidence uses p)
  exact if h : ps ≠ [] then cost (Classical.choose (least_cost ps cost h)) else 0

omit [OrderedRing R] in
theorem minCost_spec (edges : List E) (ps : List P) (uses : P → E → Bool)
    (price : E → R) (h : ps ≠ []) :
    (∃ p ∈ ps, bill edges price (incidence uses p) = minCost edges ps uses price) ∧
    ∀ p ∈ ps, minCost edges ps uses price ≤ bill edges price (incidence uses p) := by
  let q := least_cost ps (fun p => bill edges price (incidence uses p)) h
  have spec := Classical.choose_spec q
  simp only [minCost, dif_pos h]
  exact ⟨⟨_, spec.1, rfl⟩, spec.2⟩

theorem minCost_nonneg (edges : List E) (ps : List P) (uses : P → E → Bool)
    (price : E → R) (hp : nonneg edges price) :
    0 ≤ minCost edges ps uses price := by
  by_cases h : ps ≠ []
  · obtain ⟨p, _, e⟩ := (minCost_spec edges ps uses price h).1
    rw [← e]
    exact bill_nonneg edges _ _ hp (fun e _ => incidence_nonneg uses p e)
  · simp only [minCost, dif_neg h]
    exact Std.le_refl _

/-- Exact metric characterization of path routability, for any finite
nonempty path lists and nonnegative demands. -/
theorem path_iff (sessions : List I) (edges : List E) (paths : I → List P)
    (uses : P → E → Bool) (rate : I → R) (cap : E → R)
    (rates : nonneg sessions rate) (connected : ∀ i ∈ sessions, paths i ≠ []) :
    path_feasible sessions edges paths uses rate cap ↔
      ∀ price, nonneg edges price →
        bill sessions (fun i => minCost edges (paths i) uses price) rate ≤ bill edges price cap := by
  constructor
  · intro routed price hp
    exact path_weak_duality sessions edges paths uses rate cap routed price _ hp
      (fun i hi => (minCost_spec edges (paths i) uses price (connected i hi)).2)
  · exact path_routing sessions edges paths uses rate cap
      (fun price i => minCost edges (paths i) uses price) rates
      (fun price _ i hi => (minCost_spec edges (paths i) uses price (connected i hi)).1)

end K33e.LP
