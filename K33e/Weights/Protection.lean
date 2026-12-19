/-!
# Weighted sets with arbitrary parallel paths

The ambient vertex type stays fixed, so successive amalgamations may use
different pairs of vertices. Every probe has an independent natural-number
tag. This permits distinct parallel paths at coincident positions.
All sums use lists, with no decidable equality assumptions on vertices.
-/
namespace K33e.Protection

open Lean.Grind Std
noncomputable section
open Classical

variable {R V A B : Type} [CommRing R]

def total (f : A → R) : List A → R
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_append (f : A → R) (xs ys : List A) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs <;> simp only [List.nil_append, List.cons_append, total] <;> grind only

theorem total_map (f : A → B) (g : B → R) (xs : List A) :
    total g (xs.map f) = total (fun x => g (f x)) xs := by
  induction xs <;> simp_all [total]

theorem total_congr {f g : A → R} {xs : List A} (h : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    rw [total, total, hx, ih ht]

theorem total_add (f g : A → R) (xs : List A) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs <;> simp only [total] <;> grind only

theorem total_perm {xs ys : List A} (h : xs.Perm ys) (f : A → R) :
    total f xs = total f ys := by
  induction h <;> try simp only [total]
  all_goals grind only

abbrev Rows (R V : Type) := List (R × (V → Prop))

def mass (r : Rows R V) (p : (V → Prop) → Prop) :=
  total (fun h => if p h.2 then h.1 else 0) r

theorem mass_congr (r : Rows R V) {p q : (V → Prop) → Prop}
    (h : ∀ H, p H ↔ q H) : mass r p = mass r q := by
  rw [show p = q from funext (fun H => propext (h H))]

theorem mass_union (r : Rows R V) (p q : (V → Prop) → Prop) :
    mass r (fun H => p H ∨ q H) = mass r p + mass r (fun H => q H ∧ ¬p H) := by
  unfold mass
  rw [← total_add]
  apply total_congr
  rintro ⟨w, H⟩ _
  by_cases hp : p H <;> by_cases hq : q H <;> simp [hp, hq] <;> grind only

theorem mass_false (r : Rows R V) : mass r (fun _ => False) = 0 := by
  induction r <;> simp [mass, total] at * <;> grind only

def lam (k : R) (r : Rows R V) (x : V) := mass r (fun H => H x) - k

def value (k : R) (r : Rows R V) (t : List V) :=
  mass r (fun H => ∃ x ∈ t, H x) - k - total (lam k r) t

inductive Point (V R : Type) where
  | old (x : V)
  | probe (id : Nat) (x y : V) (a : R)

open Point

def sees (h : V → Prop) : Point V R → Prop
  | old x => h x
  | probe _ x y _ => h x ∧ h y

def hit (t : List (Point V R)) (h : V → Prop) := ∃ p ∈ t, sees h p

/-- The old correction is subtracted. For each selected probe the two
new rows contribute exactly the weights of their missing old endpoints. -/
def change (d : V → V → R) (k : R) (r : Rows R V) (t : List (Point V R)) :
    Point V R → R
  | old x => -lam k r x
  | probe _ x y a =>
    (if old x ∈ t then 0 else d x y - a) + (if old y ∈ t then 0 else a)

def score (d : V → V → R) (k : R) (r : Rows R V) (t : List (Point V R)) :=
  mass r (hit t) - k + total (change d k r t) t

variable {d : V → V → R} {k : R} {r : Rows R V} {t : List (Point V R)}

theorem score_old (d : V → V → R) (k : R) (r : Rows R V) (xs : List V) :
    score d k r (xs.map old) = value k r xs := by
  have a : mass r (hit (xs.map (old (R := R)))) = mass r (fun H => ∃ x ∈ xs, H x) := by
    apply mass_congr
    intro H
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨x, hx, h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨old x, List.mem_map_of_mem hx, h⟩
  have b : total (fun x => -lam k r x) xs = -total (lam k r) xs := by
    clear a
    induction xs <;> simp only [total] <;> grind only
  unfold score value
  rw [a, total_map]
  simp only [change, b]
  grind only

theorem score_perm (d : V → V → R) (k : R) (r : Rows R V)
    {s t : List (Point V R)} (e : s.Perm t) : score d k r s = score d k r t := by
  have a : hit s = hit t := by funext h; simp only [hit, e.mem_iff]
  have b : change d k r s = change d k r t := by
    funext p
    cases p <;> simp only [change, e.mem_iff]
  unfold score
  rw [a, b, total_perm e]

theorem score_empty (d : V → V → R) (k : R) (r : Rows R V) :
    score d k r [] = -k := by
  unfold score hit
  simp [mass_false, total]
  grind only

theorem score_one (d : V → V → R) (k : R) (r : Rows R V) (x : V) :
    score d k r [old x] = 0 := by
  unfold score hit
  simp [sees, total, change, lam]
  grind only

theorem score_pair (d : V → V → R) (k : R) (r : Rows R V) (x y : V) :
    score d k r [old x, old y] = k - mass r (fun H => H x ∧ H y) := by
  have hm : mass r (fun H => H x ∨ H y) + mass r (fun H => H x ∧ H y) =
      mass r (fun H => H x) + mass r (fun H => H y) := by
    unfold mass
    rw [← total_add, ← total_add]
    apply total_congr
    rintro ⟨w, H⟩ _
    by_cases hx : H x <;> by_cases hy : H y <;> simp [hx, hy] <;> grind only
  unfold score hit
  simp [sees, total, change, lam]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

structure Metric (d : V → V → R) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x y ≤ d x z + d z y

def shorter (a b : R) : R := if a ≤ b then a else b

theorem shorter_le (a b : R) : shorter a b ≤ a ∧ shorter a b ≤ b := by
  unfold shorter
  split <;> grind only

omit [CommRing R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem shorter_cases (a b : R) : shorter a b = a ∨ shorter a b = b := by
  unfold shorter
  split <;> simp

def travel (d : V → V → R) (p : Point V R) (z : V) : R :=
  match p with
  | old x => d x z
  | probe _ x y a => shorter (a + d x z) (d x y - a + d y z)

def dist (d : V → V → R) (p q : Point V R) : R :=
  match p with
  | old x => travel d q x
  | probe _ x y a => shorter (a + travel d q x) (d x y - a + travel d q y)

theorem travel_tri (m : Metric d) (p : Point V R) (z w : V) :
    travel d p z ≤ travel d p w + d w z := by
  cases p with
  | old x => exact m.tri x z w
  | probe i x y a =>
    have h₁ := m.tri x z w
    have h₂ := m.tri y z w
    have h₃ := shorter_le (a + d x z) (d x y - a + d y z)
    have h₄ := shorter_cases (a + d x w) (d x y - a + d y w)
    simp only [travel]
    grind only

theorem dist_via (m : Metric d) (p q : Point V R) (z : V) :
    dist d p q ≤ travel d p z + travel d q z := by
  cases p with
  | old x =>
    have := travel_tri m q x z
    rw [m.sym z x] at this
    change travel d q x ≤ d x z + travel d q z
    grind only
  | probe i x y a =>
    have h₁ := travel_tri m q x z
    have h₂ := travel_tri m q y z
    rw [m.sym z x] at h₁
    rw [m.sym z y] at h₂
    have h₃ := shorter_le (a + travel d q x) (d x y - a + travel d q y)
    have h₄ := shorter_cases (a + d x z) (d x y - a + d y z)
    change shorter (a + travel d q x) (d x y - a + travel d q y) ≤
      shorter (a + d x z) (d x y - a + d y z) + travel d q z
    grind only

/-- E contains the edges whose arbitrary finite parallel paths must be
allowed. All edge tests are imposed separately, so unmarked edges can
also be kept tight. -/
def Allowed (d : V → V → R) (S : V → Prop) (E : V → V → Prop) : Point V R → Prop
  | old x => S x
  | probe _ x y a => S x ∧ S y ∧ E x y ∧ x ≠ y ∧ 0 ≤ a ∧ a ≤ d x y

theorem travel_nonneg (m : Metric d) {S : V → Prop} {E : V → V → Prop} {p : Point V R}
    (h : Allowed d S E p) (z : V) : 0 ≤ travel d p z := by
  cases p with
  | old x => exact m.nonneg x z
  | probe i x y a =>
    have h₁ := m.nonneg x z
    have h₂ := m.nonneg y z
    have h₃ := shorter_cases (a + d x z) (d x y - a + d y z)
    simp only [Allowed] at h
    simp only [travel]
    grind only

def Tight (d : V → V → R) (k : R) (r : Rows R V) (u v : V) :=
  k - mass r (fun H => H u ∧ H v) = d u v

def Pays (d : V → V → R) (k : R) (r : Rows R V) (t : List (Point V R)) :=
  (t ≠ [] → 0 ≤ score d k r t) ∧
  ∀ p ∈ t, ∀ q ∈ t, p ≠ q → dist d p q ≤ score d k r t

structure Joint (d : V → V → R) (S : V → Prop) (E : V → V → Prop)
    (k : R) (r : Rows R V) : Prop where
  weights : ∀ h ∈ r, 0 ≤ h.1
  corrections : ∀ x, S x → 0 ≤ lam k r x
  tight : ∀ x y, E x y → Tight d k r x y
  pays : ∀ t, t.Nodup → (∀ p ∈ t, Allowed d S E p) → Pays d k r t

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem Joint.diameter {S : V → Prop} {E : V → V → Prop} (j : Joint d S E k r)
    (m : Metric d) (xs : List V) (nd : xs.Nodup) (sub : ∀ x ∈ xs, S x)
    (x : V) (hx : x ∈ xs) (y : V) (hy : y ∈ xs) : d x y ≤ value k r xs := by
  rw [← score_old d]
  have ok : Pays d k r (xs.map old) := by
    apply j.pays
    · exact List.Pairwise.map old (by intro a b n e; cases e; exact n rfl) nd
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      exact sub z hz
  by_cases e : x = y
  · subst y
    rw [m.diag]
    exact ok.1 (List.ne_nil_of_mem (List.mem_map_of_mem hx))
  · rw [m.sym]
    exact ok.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy) (by simpa)

end
end K33e.Protection
