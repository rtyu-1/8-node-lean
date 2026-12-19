/-!
Amalgamating weights along a tight edge.
A row records a weighted set H, with the two common vertices singled out.
Lists retain multiplicities of rows, even when the sets happen to agree.
A test consists of private vertices and two flags. The identities apply
to arbitrary lists and in particular to lists without repeated vertices.
-/
namespace K33e.Join

open Lean.Grind Std

variable {R X Y : Type}

structure Row (R X : Type) where
  weight : R
  atU : Bool
  atV : Bool
  mem : X → Bool

def covers (h : Row R X) := h.atU && h.atV

def hits (h : Row R X) (xs : List X) (u v : Bool) :=
  xs.any h.mem || (u && h.atU) || (v && h.atV)

def present (xs : List X) : Bool := !xs.isEmpty

def liftL (h : Row R X) : Row R (X ⊕ Y) :=
  ⟨h.weight, h.atU, h.atV, Sum.elim h.mem (fun _ => covers h)⟩

def liftR (h : Row R Y) : Row R (X ⊕ Y) :=
  ⟨h.weight, h.atU, h.atV, Sum.elim (fun _ => covers h) h.mem⟩

def merge (r : List (Row R X)) (s : List (Row R Y)) :=
  r.map liftL ++ s.map liftR

def both (xs : List X) (ys : List Y) : List (X ⊕ Y) :=
  xs.map Sum.inl ++ ys.map Sum.inr

variable [CommRing R]

def bit (b : Bool) : R := if b then 1 else 0

def mass : List (Row R X) → (Row R X → Bool) → R
  | [], _ => 0
  | h :: rest, p => h.weight * bit (p h) + mass rest p

def lam (k : R) (r : List (Row R X)) (p : Row R X → Bool) := mass r p - k

def loss (k : R) (r : List (Row R X)) : List X → R
  | [] => 0
  | x :: rest => lam k r (fun h => h.mem x) + loss k r rest

def F (k : R) (r : List (Row R X)) (xs : List X) (u v : Bool) :=
  mass r (fun h => hits h xs u v) - k - loss k r xs -
    bit u * lam k r Row.atU - bit v * lam k r Row.atV

def Q (r : List (Row R X)) (xs : List X) (u v : Bool) :=
  mass r (fun h => covers h && !hits h xs u v)

theorem mass_zero (r : List (Row R X)) : mass r (fun _ => false) = 0 := by
  induction r <;> simp only [mass, bit, Bool.false_eq_true, ↓reduceIte] <;> grind only

theorem Q_end (r : List (Row R X)) (xs : List X) (u v : Bool) (huv : u || v) :
    Q r xs u v = 0 := by
  unfold Q
  rw [← mass_zero r]
  congr 1
  funext h
  unfold covers hits
  grind

theorem Q_identity (k : R) (r : List (Row R X)) (xs : List X) :
    Q r xs false false = F k r xs true false + F k r xs false true -
      F k r xs true true - F k r xs false false := by
  have eq : Q r xs false false =
      mass r (fun h => hits h xs true false) + mass r (fun h => hits h xs false true) -
      mass r (fun h => hits h xs true true) - mass r (fun h => hits h xs false false) := by
    unfold Q
    induction r with
    | nil => simp only [mass]; grind only
    | cons h r ih =>
      have b : (bit (covers h && !hits h xs false false) : R) =
          bit (hits h xs true false) + bit (hits h xs false true) -
          bit (hits h xs true true) - bit (hits h xs false false) := by
        unfold hits covers
        cases xs.any h.mem <;> cases h.atU <;> cases h.atV <;>
          simp [bit] <;> grind only
      simp only [mass]
      rw [ih, b]
      grind only
  rw [eq]
  unfold F
  grind only

theorem endpoint_data (k : R) (r : List (Row R X)) :
    Q r [] false false = mass r covers ∧ F k r [] false false = -k ∧
    F k r [] true false = 0 ∧ F k r [] false true = 0 ∧
    F k r [] true true = k - mass r covers := by
  have q : Q r [] false false = mass r covers := by simp [Q, hits]
  have z : F k r [] false false = -k := by
    simp [F, hits, mass_zero, bit, loss]
    grind only
  have u : F k r [] true false = 0 := by
    simp [F, hits, bit, loss, lam]
    grind only
  have v : F k r [] false true = 0 := by
    simp [F, hits, bit, loss, lam]
    grind only
  refine ⟨q, z, u, v, ?_⟩
  have := Q_identity k r []
  grind only

theorem present_const (xs : List X) (b : Bool) :
    xs.any (fun _ => b) = (present xs && b) := by
  cases xs <;> cases b <;> simp [present]

theorem extended_mass (r : List (Row R X)) (xs : List X) (u v b : Bool) :
    mass r (fun h => hits h xs u v || (b && covers h)) =
    mass r (fun h => hits h xs u v) + bit b * Q r xs u v := by
  unfold Q
  induction r with
  | nil => simp only [mass]; grind only
  | cons h r ih =>
    have e : (bit (hits h xs u v || (b && covers h)) : R) =
        bit (hits h xs u v) + bit b * bit (covers h && !hits h xs u v) := by
      cases hits h xs u v <;> cases covers h <;> cases b <;> simp [bit] <;> grind only
    simp only [mass]
    rw [ih, e]
    grind only

theorem mass_merge (r : List (Row R X)) (s : List (Row R Y))
    (p : Row R (X ⊕ Y) → Bool) :
    mass (merge r s) p = mass r (fun h => p (liftL h)) + mass s (fun h => p (liftR h)) := by
  unfold merge
  induction r with
  | nil =>
    simp only [List.map_nil, List.nil_append, mass]
    induction s with
    | nil => simp only [List.map_nil, mass]; grind only
    | cons h s ih =>
      simp only [List.map_cons, mass, liftR] at *
      grind only
  | cons h r ih =>
    simp only [List.map_cons, List.cons_append, mass, liftL] at *
    grind only

theorem merged_hits (r : List (Row R X)) (s : List (Row R Y))
    (xs : List X) (ys : List Y) (u v : Bool) :
    mass (merge r s) (fun h => hits h (both xs ys) u v) =
      (mass r (fun h => hits h xs u v) + bit (present ys) * Q r xs u v) +
      (mass s (fun h => hits h ys u v) + bit (present xs) * Q s ys u v) := by
  rw [mass_merge, ← extended_mass, ← extended_mass]
  congr 2 <;> funext h <;>
    simp only [both, hits, List.any_append, List.any_map, Function.comp_def, liftL, liftR,
      Sum.elim_inl, Sum.elim_inr, present_const] <;> grind

variable {k l L : R} {r : List (Row R X)} {s : List (Row R Y)}

theorem merge_lambda_left (k : R) (r : List (Row R X))
    (right : F l s [] true true = L) (x : X) :
    lam (k + l - L) (merge r s) (fun h => h.mem (.inl x)) = lam k r (fun h => h.mem x) := by
  unfold lam
  rw [mass_merge]
  change mass r (fun h => h.mem x) + mass s covers - (k + l - L) = _
  rw [(endpoint_data l s).2.2.2.2] at right
  grind only

theorem merge_lambda_right (l : R) (s : List (Row R Y))
    (left : F k r [] true true = L) (y : Y) :
    lam (k + l - L) (merge r s) (fun h => h.mem (.inr y)) = lam l s (fun h => h.mem y) := by
  unfold lam
  rw [mass_merge]
  change mass r covers + mass s (fun h => h.mem y) - (k + l - L) = _
  rw [(endpoint_data k r).2.2.2.2] at left
  grind only

theorem merge_loss (left : F k r [] true true = L) (right : F l s [] true true = L)
    (xs : List X) (ys : List Y) :
    loss (k + l - L) (merge r s) (both xs ys) = loss k r xs + loss l s ys := by
  unfold both
  induction xs with
  | nil =>
    simp only [List.map_nil, List.nil_append, loss]
    induction ys with
    | nil => simp only [List.map_nil, loss]; grind only
    | cons y ys ih =>
      simp only [List.map_cons, loss, merge_lambda_right l s left]
      grind only
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, loss, merge_lambda_left k r right]
    grind only

theorem merge_endpoints (k l L : R) (r : List (Row R X)) (s : List (Row R Y)) :
    lam (k + l - L) (merge r s) Row.atU = lam k r Row.atU + lam l s Row.atU + L ∧
    lam (k + l - L) (merge r s) Row.atV = lam k r Row.atV + lam l s Row.atV + L := by
  simp only [lam, mass_merge, liftL, liftR]
  grind only

/-- Exact formula, including tests that miss one or both private sides. -/
theorem join_formula (left : F k r [] true true = L) (right : F l s [] true true = L)
    (xs : List X) (ys : List Y) (u v : Bool) :
    F (k + l - L) (merge r s) (both xs ys) u v =
      F k r xs u v + F l s ys u v + L * (1 - bit u - bit v) +
      bit (present ys) * Q r xs u v + bit (present xs) * Q s ys u v := by
  obtain ⟨hu, hv⟩ := merge_endpoints k l L r s
  unfold F
  rw [merged_hits, merge_loss left right, hu, hv]
  grind only

theorem empty_term (tight : F k r [] true true = L) (b u v : Bool) (h : b || u || v) :
    F k r [] u v + L * (1 - bit u - bit v) + bit b * Q r [] u v = 0 := by
  obtain ⟨hq, hz, hu, hv, ht⟩ := endpoint_data k r
  by_cases c : (u || v) = true
  · rw [Q_end r [] u v c]
    cases u <;> cases v <;> simp [bit] at c ⊢ <;> grind only
  · cases u <;> cases v <;> cases b <;> simp [bit] at c h ⊢ <;> grind only

theorem restrict_left (left : F k r [] true true = L) (right : F l s [] true true = L)
    (xs : List X) (u v : Bool) (ne : present xs || u || v) :
    F (k + l - L) (merge r s) (both xs []) u v = F k r xs u v := by
  rw [join_formula left right]
  have := empty_term right (present xs) u v ne
  have z : (bit (present ([] : List Y)) : R) = 0 := rfl
  rw [z]
  grind only

theorem restrict_right (left : F k r [] true true = L) (right : F l s [] true true = L)
    (ys : List Y) (u v : Bool) (ne : present ys || u || v) :
    F (k + l - L) (merge r s) (both [] ys) u v = F l s ys u v := by
  rw [join_formula left right]
  have := empty_term left (present ys) u v ne
  have z : (bit (present ([] : List X)) : R) = 0 := rfl
  rw [z]
  grind only

theorem merge_tight (left : F k r [] true true = L) (right : F l s [] true true = L) :
    F (k + l - L) (merge r s) [] true true = L :=
  (restrict_left left right [] true true rfl).trans left

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

def Nonnegative (k : R) (r : List (Row R X)) : Prop :=
  (∀ h ∈ r, 0 ≤ h.weight) ∧ 0 ≤ lam k r Row.atU ∧ 0 ≤ lam k r Row.atV ∧
  ∀ x, 0 ≤ lam k r (fun h => h.mem x)

theorem mass_nonneg (r : List (Row R X)) (p : Row R X → Bool) (hr : ∀ h ∈ r, 0 ≤ h.weight) :
    0 ≤ mass r p := by
  induction r with
  | nil => simp only [mass]; grind only
  | cons h r ih =>
    obtain ⟨hh, ht⟩ := List.forall_mem_cons.mp hr
    specialize ih ht
    rw [mass]
    cases p h <;> simp [bit] <;> grind only

theorem merge_nonnegative (left : F k r [] true true = L) (right : F l s [] true true = L)
    (hL : 0 ≤ L) (hr : Nonnegative k r) (hs : Nonnegative l s) :
    Nonnegative (k + l - L) (merge r s) := by
  obtain ⟨r₀, ru, rv, rx⟩ := hr
  obtain ⟨s₀, su, sv, sy⟩ := hs
  obtain ⟨hu, hv⟩ := merge_endpoints k l L r s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with a | a
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp a
      exact r₀ g hg
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp a
      exact s₀ g hg
  · grind only
  · grind only
  · rintro (x | y)
    · rw [merge_lambda_left k r right]; exact rx x
    · rw [merge_lambda_right l s left]; exact sy y

/-- Per-point version of the two protection bounds, clearing the denominator 2.
The first six clauses are distances and ordinary diameter bounds. -/
def Protects (k : R) (r : List (Row R X)) (xs : List X) (L du dv : R) : Prop :=
  0 ≤ du ∧ 0 ≤ dv ∧ 0 ≤ F k r xs false false ∧
  du ≤ F k r xs true false ∧ dv ≤ F k r xs false true ∧ L ≤ F k r xs true true ∧
  L + du + dv ≤ 2 * F k r xs true true ∧
  2 * F k r xs true true + (L + du + dv) ≤
    2 * (L + F k r xs true false + F k r xs false true)

/-- Any two competing routes bounding d suffice. This also covers the minimum
of the two lengths without requiring a choice of a min operation on R. -/
theorem mixed_diameter (left : F k r [] true true = L) (right : F l s [] true true = L)
    (hL : 0 ≤ L) (hr : ∀ h ∈ r, 0 ≤ h.weight) (hs : ∀ h ∈ s, 0 ≤ h.weight)
    (xs : List X) (ys : List Y) (u v : Bool) (nx : present xs) (ny : present ys)
    {xu xv yu yv d : R} (px : Protects k r xs L xu xv) (py : Protects l s ys L yu yv)
    (du : d ≤ xu + yu) (dv : d ≤ xv + yv) :
    F k r xs u v ≤ F (k + l - L) (merge r s) (both xs ys) u v ∧
    F l s ys u v ≤ F (k + l - L) (merge r s) (both xs ys) u v ∧
    d ≤ F (k + l - L) (merge r s) (both xs ys) u v := by
  rw [join_formula left right, nx, ny]
  have qx : 0 ≤ Q r xs u v := mass_nonneg r _ hr
  have qy : 0 ≤ Q s ys u v := mass_nonneg s _ hs
  have ex := Q_identity k r xs
  have ey := Q_identity l s ys
  unfold Protects at px py
  cases u <;> cases v <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] <;> grind only

end K33e.Join
