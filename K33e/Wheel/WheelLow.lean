import K33e.Wheel.WheelExpansion

/-!
# Low radial profiles on a wheel

For each rim vertex place a half-open interval of twice its radial length
on the circle. A moving point selects the vertices whose intervals contain
it. Give these cuts half the lengths of their parameter bands. Under the
two profile inequalities, the intersection of any pair is exactly the
overlap on the shorter side of the circle.
-/

noncomputable section

namespace K33e.Wheel

open Theta
open scoped Classical

namespace Low

variable {L a b c e q l h : ℝ} {xs : List ℝ}

/-- Three lifts suffice for the arcs used here. -/
def hit (L a b q : ℝ) : Prop :=
  (a < q - L ∧ q - L ≤ b) ∨ (a < q ∧ q ≤ b) ∨ (a < q + L ∧ q + L ≤ b)

def flag (L a b q : ℝ) : ℝ := if hit L a b q then 1 else 0

def marked (L a : ℝ) (xs : List ℝ) : Prop := a - L ∈ xs ∧ a ∈ xs ∧ a + L ∈ xs

private def cap (a b t : ℝ) := min t b - min t a

private def primitive (L a b t : ℝ) :=
  cap a b (t - L) + cap a b t + cap a b (t + L)

private theorem cap_step (ab : a ≤ b) (lh : l ≤ h)
    (ha : a ≤ l ∨ h ≤ a) (hb : b ≤ l ∨ h ≤ b) :
    cap a b h - cap a b l = if a < h ∧ h ≤ b then h-l else 0 := by
  unfold cap
  by_cases ha' : h ≤ a
  · rw [min_eq_left (ha'.trans ab), min_eq_left ha', min_eq_left ((lh.trans ha').trans ab),
      min_eq_left (lh.trans ha'), if_neg (fun hh => not_lt_of_ge ha' hh.1)]
    ring
  · have lo := ha.resolve_right ha'
    by_cases hb' : h ≤ b
    · rw [min_eq_left hb', min_eq_right (lo.trans lh), min_eq_left (lh.trans hb'),
        min_eq_right lo, if_pos ⟨lt_of_not_ge ha', hb'⟩]
      ring
    · have hi := hb.resolve_right hb'
      rw [min_eq_right (hi.trans lh), min_eq_right (lo.trans lh), min_eq_right hi,
        min_eq_right lo, if_neg (fun hh => hb' hh.2)]
      ring

private theorem primitive_step (ab : a ≤ b) (width : b ≤ a + L)
    (ha : marked L a xs) (hb : marked L b xs)
    (lh : l ≤ h) (cut : ∀ v ∈ xs, v ≤ l ∨ h ≤ v) :
    primitive L a b h - primitive L a b l = (h-l) * flag L a b h := by
  have down (v : ℝ) (hv : v + L ∈ xs) : v ≤ l - L ∨ h - L ≤ v := by
    rcases cut _ hv with hl|hr
    · left; linarith
    · right; linarith
  have up (v : ℝ) (hv : v - L ∈ xs) : v ≤ l + L ∨ h + L ≤ v := by
    rcases cut _ hv with hl|hr
    · left; linarith
    · right; linarith
  have u := cap_step ab (show l - L ≤ h - L from by linarith)
    (down _ ha.2.2) (down _ hb.2.2)
  have v := cap_step ab lh (cut _ ha.2.1) (cut _ hb.2.1)
  have w := cap_step ab (show l + L ≤ h + L from by linarith) (up _ ha.1) (up _ hb.1)
  unfold primitive flag hit
  rw [show cap a b (h-L) + cap a b h + cap a b (h+L) -
      (cap a b (l-L) + cap a b l + cap a b (l+L)) =
      (cap a b (h-L) - cap a b (l-L)) + (cap a b h - cap a b l) +
      (cap a b (h+L) - cap a b (l+L)) from by ring, u, v, w]
  split_ifs <;> grind only

theorem length (hL : 0 ≤ L) (ha : marked L a xs) (hb : marked L b xs)
    (lo : -L ≤ a) (hi : b ≤ 2*L) (width : b ≤ a + L) :
    weighted (bands xs 0 L) (flag L a b) = max 0 (b-a) := by
  by_cases h : a ≤ b
  · have total : weighted (bands xs 0 L) (flag L a b) =
        primitive L a b L - primitive L a b 0 := by
      rw [← telescope xs 0 L]
      unfold weighted
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨_,le,_,cut⟩ := bands_valid xs hL p hp
      exact (primitive_step h width ha hb le cut).symm
    rw [total, max_eq_right (sub_nonneg.mpr h)]
    unfold primitive
    rw [sub_self, zero_sub, zero_add, show L + L = 2*L from by ring]
    have low : cap a b (-L) = 0 := by
      rw [cap, min_eq_left (lo.trans h), min_eq_left lo, sub_self]
    have high : cap a b (2*L) = b - a := by
      rw [cap, min_eq_right hi, min_eq_right (h.trans hi)]
    rw [low, high]
    ring
  · have eq : flag L a b = fun _ => 0 := by
      funext t
      exact if_neg (by unfold hit; grind only)
    simp only [eq, weighted, mul_zero, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
    generalize bands xs 0 L = bs
    induction bs <;> simp_all only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add]

/-- Ordered endpoints distinguish which of the two possible overlaps
survives. The two endpoint inequalities exclude any overlap at the back. -/
theorem near (hL : 0 ≤ L) (ac : a ≤ c) (be : b ≤ e) (short : e ≤ a + L) :
    hit L a b q ∧ hit L c e q ↔ hit L c b q := by
  unfold hit
  grind only

theorem far (hL : 0 ≤ L) (ac : c ≤ a + L) (be : e ≤ b + L)
    (short : b ≤ c) (top : e < 2*L ∨ L = 0) (hq : 0 ≤ q) :
    hit L a b q ∧ hit L c e q ↔ hit L a (e - L) q := by
  unfold hit
  grind only

private theorem congr_weight {f g : ℝ → ℝ} (xs : List ℝ) (hL : 0 ≤ L)
    (eq : ∀ t, 0 ≤ t → f t = g t) :
    weighted (bands xs 0 L) f = weighted (bands xs 0 L) g := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨lo,le,_,_⟩ := bands_valid xs hL p hp
  rw [eq p.2 (lo.trans le)]

private theorem times {r s : ℝ} (eq : hit L a b q ∧ hit L c e q ↔ hit L r s q) :
    flag L a b q * flag L c e q = flag L r s q := by
  unfold flag
  split_ifs <;> grind only

variable {m x y p r : ℝ}

theorem overlap_ordered (hx : 0 ≤ x) (hy : y ≤ 2*m) (order : x ≤ y)
    (hp : 0 ≤ p ∧ p ≤ m) (hr : 0 ≤ r ∧ r ≤ m)
    (hl : |p-r| ≤ circleDist m x y) (hu : p+r ≤ 2*m - circleDist m x y)
    (markedX : marked (2*m) (x-p) xs ∧ marked (2*m) (x+p) xs)
    (markedY : marked (2*m) (y-r) xs ∧ marked (2*m) (y+r-2*m) xs) :
    weighted (bands xs 0 (2*m))
      (fun t => flag (2*m) (x-p) (x+p) t * flag (2*m) (y-r) (y+r) t) =
      max 0 (p + r - circleDist m x y) := by
  have hm : 0 ≤ 2*m := by linarith
  rw [circleDist, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr order)] at hl hu ⊢
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  by_cases nearSide : y-x ≤ 2*m-(y-x)
  · rw [min_eq_left nearSide] at hl₁ hl₂ hu ⊢
    have eq (t : ℝ) (_ : 0 ≤ t) :
        flag (2*m) (x-p) (x+p) t * flag (2*m) (y-r) (y+r) t =
        flag (2*m) (y-r) (x+p) t := by
      apply times
      exact near hm (by linarith) (by linarith) (by linarith)
    rw [congr_weight xs hm eq, length hm markedY.1 markedX.2 (by linarith)
      (by linarith) (by linarith)]
    congr 1
    ring
  · rw [min_eq_right (le_of_not_ge nearSide)] at hl₁ hl₂ hu ⊢
    have eq (t : ℝ) (ht : 0 ≤ t) :
        flag (2*m) (x-p) (x+p) t * flag (2*m) (y-r) (y+r) t =
        flag (2*m) (x-p) (y+r-2*m) t := by
      apply times
      exact far hm (by linarith) (by linarith) (by linarith) (.inl (by linarith)) ht
    rw [congr_weight xs hm eq, length hm markedX.1 markedY.2 (by linarith)
      (by linarith) (by linarith)]
    congr 1
    ring

variable {V : Type}

def stops (L a : ℝ) := [a-L, a, a+L]

def thresholds (vs : List V) (m : ℝ) (t p : V → ℝ) :=
  vs.flatMap fun x => stops (2*m) (t x - p x) ++ stops (2*m) (t x + p x) ++
    stops (2*m) (t x + p x - 2*m)

theorem markers (vs : List V) (m : ℝ) (t p : V → ℝ) (x : V) (hx : x ∈ vs) :
    let xs := thresholds vs m t p
    marked (2*m) (t x - p x) xs ∧ marked (2*m) (t x + p x) xs ∧
      marked (2*m) (t x + p x - 2*m) xs := by
  have mem (r : ℝ) (hr : r ∈ stops (2*m) (t x - p x) ++ stops (2*m) (t x + p x) ++
      stops (2*m) (t x + p x - 2*m)) : r ∈ thresholds vs m t p :=
    List.mem_flatMap.mpr ⟨x,hx,hr⟩
  simp only [marked]
  repeat' constructor
  all_goals apply mem; simp [stops]

def inside (m : ℝ) (t p : V → ℝ) (x : V) := flag (2*m) (t x - p x) (t x + p x)

theorem single (vs : List V) (m : ℝ) (t p : V → ℝ) (x : V) (hx : x ∈ vs)
    (ht : 0 ≤ t x ∧ t x ≤ 2*m) (hp : 0 ≤ p x ∧ p x ≤ m) :
    weighted (bands (thresholds vs m t p) 0 (2*m)) (inside m t p x) = 2*p x := by
  have mark := markers vs m t p x hx
  rw [inside, length (by linarith) mark.1 mark.2.1 (by linarith) (by linarith)
    (by linarith), max_eq_right (by linarith)]
  ring

theorem overlap (vs : List V) (m : ℝ) (t p : V → ℝ) (x y : V)
    (hx : x ∈ vs) (hy : y ∈ vs) (tx : 0 ≤ t x ∧ t x ≤ 2*m) (ty : 0 ≤ t y ∧ t y ≤ 2*m)
    (px : 0 ≤ p x ∧ p x ≤ m) (py : 0 ≤ p y ∧ p y ≤ m)
    (hl : |p x-p y| ≤ circleDist m (t x) (t y))
    (hu : p x+p y ≤ 2*m - circleDist m (t x) (t y)) :
    weighted (bands (thresholds vs m t p) 0 (2*m))
      (fun q => inside m t p x q * inside m t p y q) =
      max 0 (p x + p y - circleDist m (t x) (t y)) := by
  have mx := markers vs m t p x hx
  have my := markers vs m t p y hy
  rcases le_total (t x) (t y) with order|order
  · exact overlap_ordered tx.1 ty.2 order px py hl hu ⟨mx.1,mx.2.1⟩ ⟨my.1,my.2.2⟩
  · have sym : circleDist m (t x) (t y) = circleDist m (t y) (t x) := by
      rw [circleDist, circleDist, abs_sub_comm]
    rw [sym, abs_sub_comm] at hl
    rw [sym, add_comm (p x)] at hu ⊢
    have eq : (fun q => inside m t p x q * inside m t p y q) =
        fun q => inside m t p y q * inside m t p x q := funext fun _ => mul_comm _ _
    rw [eq]
    exact overlap_ordered ty.1 tx.2 order py px hl hu ⟨my.1,my.2.1⟩ ⟨mx.1,mx.2.2⟩

/-- The hub always has label zero. -/
def label (m : ℝ) (t p : V → ℝ) (q : ℝ) : Option V → Nat
  | none => 0
  | some x => if hit (2*m) (t x - p x) (t x + p x) q then 1 else 0

def cuts (m : ℝ) (t p : V → ℝ) (bs : List Band) : List (Term (Option V) ℝ) :=
  bs.map fun b => ⟨(b.2 - b.1)/2, .cut, label m t p b.2⟩

theorem radial (m : ℝ) (t p : V → ℝ) (bs : List Band) (x : V) :
    sumDist (cuts m t p bs) (some x) none = weighted bs (inside m t p x) / 2 := by
  induction bs with
  | nil => simp [cuts, sumDist, weighted]
  | cons b bs ih =>
    rw [cuts, List.map_cons, sumDist, blend, distance, ← cuts, ih]
    simp only [weighted, List.map_cons, List.sum_cons, inside, flag, label]
    split_ifs <;> norm_num [d]
    ring

theorem rim (m : ℝ) (t p : V → ℝ) (bs : List Band) (x y : V) :
    sumDist (cuts m t p bs) (some x) (some y) =
      (weighted bs (inside m t p x) + weighted bs (inside m t p y)) / 2 -
      weighted bs (fun q => inside m t p x q * inside m t p y q) := by
  induction bs with
  | nil => simp [cuts, sumDist, weighted]
  | cons b bs ih =>
    rw [cuts, List.map_cons, sumDist, blend, distance, ← cuts, ih]
    simp only [weighted, List.map_cons, List.sum_cons, inside, flag, label]
    split_ifs <;> norm_num [d] <;> ring

end Low

open Low

theorem low_expansion_total {V : Type} (vs : List V) (m : ℝ) (t p : V → ℝ)
    (hm : 0 ≤ m) (hb : ∀ x ∈ vs, 0 ≤ t x ∧ t x ≤ 2*m)
    (hp : ∀ x ∈ vs, 0 ≤ p x ∧ p x ≤ m)
    (hl : ∀ x ∈ vs, ∀ y ∈ vs, |p x-p y| ≤ circleDist m (t x) (t y))
    (hu : ∀ x ∈ vs, ∀ y ∈ vs, p x + p y ≤ 2*m-circleDist m (t x) (t y)) :
    ∃ ts : List (Term (Option V) ℝ),
      (∀ z ∈ ts, 0 ≤ z.cost ∧ z.kind = .cut ∧ z.label none = 0 ∧ ∀ x, z.label (some x) ≤ 1) ∧
      (∀ x ∈ vs, sumDist ts (some x) none = p x) ∧
      ∀ x ∈ vs, ∀ y ∈ vs, sumDist ts (some x) (some y) =
        min (circleDist m (t x) (t y)) (p x+p y) := by
  refine ⟨cuts m t p (bands (thresholds vs m t p) 0 (2*m)), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp hz
    have le := (bands_valid _ (by linarith : 0 ≤ 2*m) b h).2.1
    refine ⟨div_nonneg (sub_nonneg.mpr le) (by norm_num), rfl, rfl, ?_⟩
    intro x
    change label m t p b.2 (some x) ≤ 1
    rw [label]
    split <;> decide
  · intro x hx
    rw [radial, single vs m t p x hx (hb x hx) (hp x hx)]
    ring
  · intro x hx y hy
    rw [Low.rim, single vs m t p x hx (hb x hx) (hp x hx),
      single vs m t p y hy (hb y hy) (hp y hy),
      overlap vs m t p x y hx hy (hb x hx) (hb y hy) (hp x hx) (hp y hy)
        (hl x hx y hy) (hu x hx y hy)]
    rw [max_def, min_def]
    split_ifs <;> linarith

theorem low_expansion {V : Type} (vs : List V) (m : ℝ) (t p : V → ℝ)
    (hm : 0 ≤ m) (hb : ∀ x ∈ vs, 0 ≤ t x ∧ t x ≤ 2*m)
    (hp : ∀ x ∈ vs, 0 ≤ p x ∧ p x ≤ m)
    (hl : ∀ x ∈ vs, ∀ y ∈ vs, |p x-p y| ≤ circleDist m (t x) (t y))
    (hu : ∀ x ∈ vs, ∀ y ∈ vs, p x + p y ≤ 2*m-circleDist m (t x) (t y)) :
    ∃ ts : List (Term (Option V) ℝ),
      (∀ z ∈ ts, 0 ≤ z.cost ∧ z.kind = .cut ∧ z.label none = 0 ∧ ∀ x ∈ vs, z.label (some x) ≤ 1) ∧
      (∀ x ∈ vs, sumDist ts (some x) none = p x) ∧
      ∀ x ∈ vs, ∀ y ∈ vs, sumDist ts (some x) (some y) =
        min (circleDist m (t x) (t y)) (p x+p y) := by
  obtain ⟨ts, valid, radial, rim⟩ := low_expansion_total vs m t p hm hb hp hl hu
  refine ⟨ts, ?_, radial, rim⟩
  intro z hz
  obtain ⟨pos, kind, hub, labels⟩ := valid z hz
  exact ⟨pos, kind, hub, fun x _ => labels x⟩

end K33e.Wheel
