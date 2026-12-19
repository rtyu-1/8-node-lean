import Std

/-!
# Simultaneous rim inequalities for cuts and wheel K₂,₃ atoms

The six low bits are the columns in (six), ordered Uh, Vh, UB, VB, u*A, v*A.
Labels 0,...,6 stand for U−u*, u*, V−v*, v*, A, B, h.  For cuts only
columns and labels 0 and 1 are used.  The tests below do not enumerate
wheel sizes or bound the number of points in a set. We retain the two
representative flags and a lower bound on the union of columns hit.
All finite calculations are checked by kernel reduction.
-/

namespace K33e.Wheel

inductive Atom where
  | cut | k23

abbrev Edge := Nat × Nat

def k : Atom → Nat
  | .cut => 1
  | .k23 => 2

def labels : Atom → List Nat
  | .cut => [0, 1]
  | .k23 => [0, 1, 2, 3, 4, 5, 6]

def rim : Atom → List Edge
  | .cut => [(0,0), (0,1), (1,1), (1,0)]
  | .k23 => [(0,0), (0,1), (1,4), (4,4), (4,3), (3,2), (2,2),
             (2,5), (3,5), (5,5), (5,0), (5,1)]

def spoke : Atom → List Edge
  | .cut => [(0,0), (1,0)]
  | .k23 => [(0,6), (1,6), (2,6), (3,6), (4,6), (5,6)]

def cols : Atom → Nat → Nat
  | .cut, x => if x = 0 then 1 else 2
  | .k23, x => [5,21,10,42,48,12,3][x]?.getD 0

def d : Atom → Nat → Nat → Nat
  | .cut, x, y => if x = y then 0 else 1
  | .k23, x, y =>
    if x = y ∨ (x < 4 ∧ y < 4 ∧ x / 2 = y / 2) then 0
    else if (x < 4) ↔ (y < 4) then 2 else 1

def card (m : Nat) : Nat :=
  (m.testBit 0).toNat + (m.testBit 1).toNat + (m.testBit 2).toNat +
  (m.testBit 3).toNat + (m.testBit 4).toNat + (m.testBit 5).toNat

def correction : Atom → Nat → Nat
  | .cut, _ => 0
  | .k23, x => if x = 1 ∨ x = 3 then 1 else 0

def L (a : Atom) (e : Edge) := d a e.1 e.2
def common (a : Atom) (e : Edge) := cols a e.1 &&& cols a e.2
def both (a : Atom) (e : Edge) := cols a e.1 ||| cols a e.2
def straight (a : Atom) (e f : Edge) := d a e.1 f.1 + d a e.2 f.2
def crossed (a : Atom) (e f : Edge) := d a e.1 f.2 + d a e.2 f.1
def twiceD (a : Atom) (e f : Edge) :=
  L a e + L a f + min (straight a e f) (crossed a e f)
def twiceR (a : Atom) (e : Edge) (x : Nat) :=
  L a e + d a e.1 x + d a e.2 x

/-- Minimum columns forced by representatives, and their total correction. -/
def reps : Atom → List (Nat × Nat)
  | .cut => [(0,0)]
  | .k23 => [(0,0), (21,1), (42,1), (63,2)]

def piece (a : Atom) (e : Edge) (full : Bool) :=
  if full then both a e else common a e

def price (a : Atom) (e : Edge) (full : Bool) :=
  if full then 0 else L a e

private def basics (a : Atom) : Bool :=
  ((labels a).all fun x => decide (card (cols a x) = k a + correction a x)) &&
  ((rim a ++ spoke a).all fun e => decide (
    e.1 ∈ labels a ∧ e.2 ∈ labels a ∧
    L a e + card (common a e) = k a ∧
    (e.1 = e.2 → correction a e.1 = 0))) &&
  ((rim a).all fun e => (rim a).all fun f => decide (
    (L a e = 0 ∨ L a f = 0 ∨ straight a e f ≠ 0 → crossed a e f ≤ straight a e f) ∧
    twiceD a e f + 2 * card (common a e &&& common a f) ≤ 2 * k a))

private def one (a : Atom) : Bool :=
  (reps a).all fun r => (labels a).all fun x =>
    ((labels a).all fun y => decide
      (k a + r.2 + d a x y ≤ card (r.1 ||| cols a x ||| cols a y))) &&
    ((rim a).all fun e => decide (
      2 * (k a + r.2) + twiceR a e x ≤ 2 * card (r.1 ||| cols a x ||| both a e) ∧
      2 * (k a + r.2) + twiceR a e x ≤
        2 * (card (r.1 ||| cols a x ||| common a e) + L a e)))

private def two (a : Atom) : Bool :=
  (reps a).all fun r => (rim a).all fun e => (rim a).all fun f =>
    [false, true].all fun i => [false, true].all fun j =>
      decide (2 * (k a + r.2) + twiceD a e f ≤
        2 * (card (r.1 ||| piece a e i ||| piece a f j) + price a e i + price a f j))

set_option maxHeartbeats 4000000 in
private theorem basics_ok (a : Atom) : basics a = true := by cases a <;> decide +kernel
set_option maxHeartbeats 4000000 in
private theorem one_ok (a : Atom) : one a = true := by cases a <;> decide +kernel
set_option maxHeartbeats 4000000 in
private theorem two_ok (a : Atom) : two a = true := by cases a <;> decide +kernel

theorem column_total {a : Atom} {x : Nat} (hx : x ∈ labels a) :
    card (cols a x) = k a + correction a x :=
  of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (basics_ok a)).1).1 x hx)

theorem edge_tight {a : Atom} {e : Edge} (he : e ∈ rim a ++ spoke a) :
    e.1 ∈ labels a ∧ e.2 ∈ labels a ∧ L a e + card (common a e) = k a ∧
    (e.1 = e.2 → correction a e.1 = 0) :=
  of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (basics_ok a)).1).2 e he)

/-- The excluded case is two occurrences of the same positive oriented
fibre transition. In the cyclic word U,A,V,B each occurs exactly once. -/
theorem rim_pair {a : Atom} {e f : Edge} (he : e ∈ rim a) (hf : f ∈ rim a) :
    (L a e = 0 ∨ L a f = 0 ∨ straight a e f ≠ 0 → crossed a e f ≤ straight a e f) ∧
    twiceD a e f + 2 * card (common a e &&& common a f) ≤ 2 * k a :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (basics_ok a)).2 e he) f hf)

def sub (m n : Nat) : Prop := ∀ i, m.testBit i = true → n.testBit i = true

theorem sub.refl (m : Nat) : sub m m := fun _ h => h

theorem sub.trans {m n p : Nat} (h : sub m n) (g : sub n p) : sub m p :=
  fun i hi => g i (h i hi)

theorem sub.merge {m n p : Nat} (h : sub m p) (g : sub n p) :
    sub (m ||| n) p := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (g i)

theorem sub.left {m n : Nat} (p : Nat) (h : sub m n) : sub m (n ||| p) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact Or.inl (h i hi)

theorem sub.right {m n : Nat} (p : Nat) (h : sub m n) : sub m (p ||| n) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true]
  exact Or.inr (h i hi)

theorem sub.card_le {m n : Nat} (h : sub m n) : card m ≤ card n := by
  have hb (i) : (m.testBit i).toNat ≤ (n.testBit i).toNat := by
    specialize h i
    cases hm : m.testBit i <;> cases hn : n.testBit i <;> simp_all
  unfold card
  repeat' first | apply Nat.add_le_add | exact hb _

theorem card_inter (m u v : Nat) :
    card (m ||| u) + card (m ||| v) =
    card (m ||| u ||| v) + card (m ||| (u &&& v)) := by
  have h (i) :
      ((m ||| u).testBit i).toNat + ((m ||| v).testBit i).toNat =
      ((m ||| u ||| v).testBit i).toNat + ((m ||| (u &&& v)).testBit i).toNat := by
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases m.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> decide
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  unfold card
  omega

/-- A list of labels need not be duplicate-free. Different old vertices
may have identical labels. Only u* and v* contribute to the correction. -/
def hits (a : Atom) : List Nat → Nat
  | [] => 0
  | x :: X => hits a X ||| cols a x

def rep : Atom → List Nat → Nat × Nat
  | .cut, _ => (0,0)
  | .k23, X =>
    if 1 ∈ X then (if 3 ∈ X then (63,2) else (21,1))
    else if 3 ∈ X then (42,1) else (0,0)

/-- Signature form of F, for use on nonempty lists. -/
def F (a : Atom) (X : List Nat) := card (hits a X) - (k a + (rep a X).2)
def Q (a : Atom) (X : List Nat) (m : Nat) := card (hits a X ||| m) - card (hits a X)
def J (a : Atom) (X : List Nat) (e : Edge) (full : Bool) :=
  if full then 0 else L a e + Q a X (common a e)

theorem hits_mem {a : Atom} {X : List Nat} {x : Nat} (hx : x ∈ X) :
    sub (cols a x) (hits a X) := by
  induction X with
  | nil => simp at hx
  | cons y X ih =>
    rw [hits]
    rcases List.mem_cons.mp hx with rfl | h
    · exact sub.right _ (sub.refl _)
    · exact sub.left _ (ih h)

theorem rep_info (a : Atom) (X : List Nat) :
    rep a X ∈ reps a ∧ sub (rep a X).1 (hits a X) := by
  have nil : sub 0 (hits a X) := by intro i h; simp at h
  cases a with
  | cut => exact ⟨by simp [rep, reps], nil⟩
  | k23 =>
    by_cases h : 1 ∈ X <;> by_cases g : 3 ∈ X <;> simp [rep, reps, h, g]
    · exact sub.merge (hits_mem (a := .k23) h) (hits_mem g)
    · exact hits_mem (a := .k23) h
    · exact hits_mem (a := .k23) g
    · exact nil

theorem diameter_aux {a : Atom} {X : List Nat} {x y : Nat}
    (hx : x ∈ labels a) (hy : y ∈ labels a) (tx : x ∈ X) (ty : y ∈ X) :
    k a + (rep a X).2 + d a x y ≤ card (hits a X) := by
  obtain ⟨hr, hs⟩ := rep_info a X
  have h := List.all_eq_true.mp (List.all_eq_true.mp (one_ok a) _ hr) x hx
  have b := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 y hy)
  exact Nat.le_trans b ((hs.merge (hits_mem tx)).merge (hits_mem ty)).card_le

theorem diameter {a : Atom} {X : List Nat} {x y : Nat}
    (hx : x ∈ labels a) (hy : y ∈ labels a) (tx : x ∈ X) (ty : y ∈ X) :
    d a x y ≤ F a X := by
  have := diameter_aux hx hy tx ty
  unfold F
  omega

theorem Q_count (a : Atom) (X : List Nat) (u : Nat) :
    card (hits a X) + Q a X u = card (hits a X ||| u) := by
  have := (sub.left u (sub.refl (hits a X))).card_le
  unfold Q
  omega

theorem Q_inter (a : Atom) (X : List Nat) (u v : Nat) :
    card (hits a X) + Q a X u + Q a X v =
      card (hits a X ||| u ||| v) + Q a X (u &&& v) := by
  have := card_inter (hits a X) u v
  have hu := Q_count a X u
  have hv := Q_count a X v
  have huv := Q_count a X (u &&& v)
  omega

theorem protect_Q {a : Atom} {X : List Nat} {x : Nat} {e : Edge}
    (he : e ∈ rim a) (hx : x ∈ labels a) (tx : x ∈ X) :
    twiceR a e x ≤ 2 * (F a X + L a e + Q a X (common a e)) := by
  obtain ⟨hr, hs⟩ := rep_info a X
  have h := List.all_eq_true.mp (List.all_eq_true.mp (one_ok a) _ hr) x hx
  have b := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he)).2
  have hm := (sub.merge (sub.left (common a e) (hs.merge (hits_mem tx)))
    (sub.right (hits a X) (sub.refl _))).card_le
  have hq := Q_count a X (common a e)
  unfold F
  omega

theorem protect_lower {a : Atom} {X : List Nat} {x : Nat} {e : Edge}
    (he : e ∈ rim a) (hx : x ∈ labels a) (tx : x ∈ X)
    (tu : e.1 ∈ X) (tv : e.2 ∈ X) :
    twiceR a e x ≤ 2 * F a X := by
  obtain ⟨hr, hs⟩ := rep_info a X
  have h := List.all_eq_true.mp (List.all_eq_true.mp (one_ok a) _ hr) x hx
  have b := (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he)).1
  have hb : sub (both a e) (hits a X) := (hits_mem tu).merge (hits_mem tv)
  have hm := ((hs.merge (hits_mem tx)).merge hb).card_le
  unfold F
  omega

/-- The test only uses the positive membership information. In particular
it never identifies an absent endpoint with a present point of the same type. -/
def allowed (X : List Nat) (e : Edge) (i : Bool) :=
  i = true → e.1 ∈ X ∧ e.2 ∈ X

private theorem piece_le {X : List Nat} {e : Edge} {i : Bool} (a : Atom)
    (h : allowed X e i) : sub (piece a e i) (hits a X ||| common a e) := by
  cases i
  · exact sub.right _ (sub.refl _)
  · obtain ⟨hu, hv⟩ := h rfl
    exact sub.left _ ((hits_mem hu).merge (hits_mem hv))

private theorem J_eq {X : List Nat} {e : Edge} {i : Bool} (a : Atom)
    (h : allowed X e i) : J a X e i = price a e i + Q a X (common a e) := by
  cases i
  · rfl
  · have hc : sub (common a e) (hits a X) := by
      intro n hn
      rw [common, Nat.testBit_and, Bool.and_eq_true] at hn
      exact hits_mem (h rfl).1 n hn.1
    have := ((sub.refl _).merge hc).card_le
    simp only [J, price, Q, if_true]
    omega

theorem double_bound {a : Atom} {X : List Nat} {e f : Edge} {i j : Bool}
    (he : e ∈ rim a) (hf : f ∈ rim a) (hi : allowed X e i) (hj : allowed X f j) :
    2 * (k a + (rep a X).2) + twiceD a e f ≤
    2 * (card (hits a X ||| common a e ||| common a f) + price a e i + price a f j) := by
  obtain ⟨hr, hs⟩ := rep_info a X
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (two_ok a) _ hr) e he) f hf
  have mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  have b := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (mem i)) j (mem j))
  have hm : sub (rep a X).1 (hits a X ||| common a e) := hs.left _
  have hn : sub (hits a X ||| common a f) (hits a X ||| common a e ||| common a f) :=
    sub.merge (((sub.refl _).left _).left _) ((sub.refl _).right _)
  have hc := (sub.merge ((hm.merge (piece_le a hi)).left (common a f))
    ((piece_le a hj).trans hn)).card_le
  omega

theorem single_bound {a : Atom} {X : List Nat} {e : Edge} {x : Nat} {i : Bool}
    (he : e ∈ rim a) (hx : x ∈ labels a) (tx : x ∈ X) (hi : allowed X e i) :
    2 * (k a + (rep a X).2) + twiceR a e x ≤
    2 * (card (hits a X ||| common a e) + price a e i) := by
  have hb := diameter_aux hx hx tx tx
  cases i
  · have h := protect_Q he hx tx
    have hq := Q_count a X (common a e)
    unfold F at h
    simp only [price, Bool.false_eq_true, ↓reduceIte]
    omega
  · have h := protect_lower he hx tx (hi rfl).1 (hi rfl).2
    have hm := ((sub.refl (hits a X)).left (common a e)).card_le
    unfold F at h
    omega

theorem crossT {a : Atom} {X : List Nat} {e f : Edge} {i j : Bool}
    (he : e ∈ rim a) (hf : f ∈ rim a) (hi : allowed X e i) (hj : allowed X f j) :
    twiceD a e f + 2 * Q a X (common a e &&& common a f) ≤
    2 * (F a X + J a X e i + J a X f j) := by
  have hc := double_bound he hf hi hj
  have hq := Q_inter a X (common a e) (common a f)
  rw [J_eq a hi, J_eq a hj]
  unfold F
  omega

/-- An edge never repeats a label with positive correction. -/
theorem rep_inter {a : Atom} {e : Edge} (he : e ∈ rim a ++ spoke a) (X : List Nat) :
    (rep a (e.1 :: X)).2 + (rep a (e.2 :: X)).2 =
    (rep a (e.2 :: e.1 :: X)).2 + (rep a X).2 := by
  have h := (edge_tight he).2.2.2
  cases a with
  | cut => rfl
  | k23 =>
    have form (Y : List Nat) :
        (rep .k23 Y).2 = (if 1 ∈ Y then 1 else 0) + (if 3 ∈ Y then 1 else 0) := by
      by_cases h1 : 1 ∈ Y <;> by_cases h3 : 3 ∈ Y <;> simp [rep, h1, h3]
    have identity (n : Nat) (hn : n = 1 ∨ n = 3) :
        (if n ∈ e.1 :: X then 1 else 0) + (if n ∈ e.2 :: X then 1 else 0) =
          (if n ∈ e.2 :: e.1 :: X then 1 else 0) + (if n ∈ X then 1 else 0) := by
      have hne : ¬(n = e.1 ∧ n = e.2) := by
        rintro ⟨rfl, heq⟩
        simpa [correction, hn] using h heq
      simp only [List.mem_cons]
      split <;> split <;> split <;> split <;> simp_all <;> omega
    simp only [form]
    have h1 := identity 1 (Or.inl rfl)
    have h3 := identity 3 (Or.inr rfl)
    omega

theorem add_Q {a : Atom} {X : List Nat} {x : Nat} {e : Edge}
    (he : e ∈ rim a) (hx : x ∈ labels a) (tx : x ∈ X) :
    F a (e.1 :: X) + F a (e.2 :: X) =
    F a (e.2 :: e.1 :: X) + F a X + Q a X (common a e) := by
  have bound {Y : List Nat} (hy : x ∈ Y) : k a + (rep a Y).2 ≤ card (hits a Y) :=
    Nat.le_trans (Nat.le_add_right _ _) (diameter_aux hx hx hy hy)
  have hx0 := bound tx
  have hx1 := bound (List.mem_cons_of_mem e.1 tx)
  have hx2 := bound (List.mem_cons_of_mem e.2 tx)
  have hx12 := bound (List.mem_cons_of_mem e.2 (List.mem_cons_of_mem e.1 tx))
  have hr := rep_inter (List.mem_append_left (spoke a) he) X
  have hc := card_inter (hits a X) (cols a e.1) (cols a e.2)
  have hq := Q_count a X (common a e)
  simp only [F, hits, common] at hx1 hx2 hx12 hq ⊢
  omega

/-- Both sides of (protect) for the same six rows, pointwise in x ∈ X. -/
theorem protect {a : Atom} {X : List Nat} {x : Nat} {e : Edge}
    (he : e ∈ rim a) (hx : x ∈ labels a) (tx : x ∈ X) :
    twiceR a e x ≤ 2 * F a (e.2 :: e.1 :: X) ∧
    2 * F a (e.2 :: e.1 :: X) + twiceR a e x ≤
      2 * (L a e + F a (e.1 :: X) + F a (e.2 :: X)) := by
  refine ⟨protect_lower he hx (by simp [tx]) (by simp) (by simp), ?_⟩
  have := add_Q he hx tx
  have := protect_Q he hx tx
  omega

/-! ## The signature agrees with the original weighted-row definition. -/

/-- Ordinary labels can repeat arbitrarily. A label of positive correction
must occur at most once in the list of old vertices. -/
def Valid (a : Atom) (X : List Nat) :=
  (∀ x ∈ X, x ∈ labels a) ∧ (X.filter fun x => correction a x != 0).Nodup

def size (a : Atom) (X : List Nat) (i : Nat) :=
  (X.filter fun x => (cols a x).testBit i).length

def six (f : Nat → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem size_pos (a : Atom) (X : List Nat) (i : Nat) :
    (hits a X).testBit i = true ↔ 0 < size a X i := by
  induction X with
  | nil => simp [size, hits]
  | cons x X ih =>
    rw [hits, Nat.testBit_or, Bool.or_eq_true, ih]
    unfold size
    rw [List.filter_cons]
    cases (cols a x).testBit i <;> simp

theorem Q_formula (a : Atom) (X : List Nat) (u : Nat) :
    Q a X u = six (fun i => if u.testBit i = true ∧ size a X i = 0 then 1 else 0) := by
  have h (i) :
      ((hits a X ||| u).testBit i).toNat =
      ((hits a X).testBit i).toNat + (if u.testBit i = true ∧ size a X i = 0 then 1 else 0) := by
    rw [Nat.testBit_or]
    have hi := size_pos a X i
    cases h1 : (hits a X).testBit i <;> cases h2 : u.testBit i <;>
      simp [h1] at hi ⊢ <;> omega
  have := Q_count a X u
  unfold card at this
  rw [h 0, h 1, h 2, h 3, h 4, h 5] at this
  dsimp only [six]
  omega

theorem rep_cons {a : Atom} {x : Nat} {X : List Nat}
    (h : correction a x ≠ 0 → x ∉ X) :
    (rep a (x :: X)).2 = (rep a X).2 + correction a x := by
  cases a with
  | cut => rfl
  | k23 =>
    by_cases h1 : x = 1
    · subst x
      have hh := h (by decide)
      by_cases h3 : 3 ∈ X <;> simp [rep, correction, h3, hh]
    by_cases h3 : x = 3
    · subst x
      have hh := h (by decide)
      by_cases hx : 1 ∈ X <;> simp [rep, correction, hx, hh]
    simp [rep, correction, h1, h3, Ne.symm h1, Ne.symm h3]

theorem incidence_sum {a : Atom} {X : List Nat} (h : Valid a X) :
    six (size a X) = k a * X.length + (rep a X).2 := by
  induction X with
  | nil => cases a <;> rfl
  | cons x X ih =>
    have hx := h.1 x (List.mem_cons_self ..)
    have hn := h.2
    rw [List.filter_cons] at hn
    have ht : Valid a X := by
      refine ⟨fun y hy => h.1 y (List.mem_cons_of_mem x hy), ?_⟩
      split at hn
      · exact (List.nodup_cons.mp hn).2
      · exact hn
    have hr : correction a x ≠ 0 → x ∉ X := by
      intro hc hm
      rw [if_pos (show (correction a x != 0) = true by simp [hc]), List.nodup_cons] at hn
      exact hn.1 (List.mem_filter.mpr ⟨hm, by simp [hc]⟩)
    have step (i) : size a (x :: X) i =
        size a X i + ((cols a x).testBit i).toNat := by
      unfold size
      rw [List.filter_cons]
      cases (cols a x).testBit i <;> simp
    have hc := column_total hx
    specialize ih ht
    rw [rep_cons hr, List.length_cons, Nat.mul_succ]
    unfold six at ih ⊢
    unfold card at hc
    simp only [step]
    omega

theorem F_formula {a : Atom} {X : List Nat} (h : Valid a X) (hne : X ≠ []) :
    F a X + six (fun i => size a X i - 1) = k a * (X.length - 1) := by
  have step (i) : size a X i =
      ((hits a X).testBit i).toNat + (size a X i - 1) := by
    have hi := size_pos a X i
    cases hi' : (hits a X).testBit i <;> simp [hi'] at hi ⊢ <;> omega
  have ht := incidence_sum h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil X hne
  have hd := diameter_aux (h.1 x hx) (h.1 x hx) hx hx
  have ht' : six (size a X) =
      card (hits a X) + six (fun i => size a X i - 1) := by
    dsimp only [six, card]
    have h0 := step 0
    have h1 := step 1
    have h2 := step 2
    have h3 := step 3
    have h4 := step 4
    have h5 := step 5
    omega
  unfold F
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

theorem F_edge {a : Atom} {e : Edge} (he : e ∈ rim a ++ spoke a) :
    F a [e.2, e.1] = L a e := by
  obtain ⟨hu, hv, hl, hn⟩ := edge_tight he
  have h1 : (rep a [e.1]).2 = correction a e.1 := by
    rw [rep_cons (by simp)]
    cases a <;> simp [rep]
  have h2 : (rep a [e.2, e.1]).2 = correction a e.1 + correction a e.2 := by
    rw [rep_cons, h1]
    intro h2
    simp only [List.mem_singleton]
    intro heq
    exact h2 (heq.symm ▸ hn heq.symm)
  have hc := card_inter 0 (cols a e.1) (cols a e.2)
  have hu' := column_total hu
  have hv' := column_total hv
  simp only [F, h2, hits, Nat.zero_or, common] at hl hc ⊢
  omega

/-! ## From an arbitrarily long cyclic word to the table of transitions. -/

open List (replicate)

/-- The extra vertices in U,V,A,B are counted from the mandatory vertices
u*,v*, and one point each of A,B. The last vertex is in B. -/
def word (i j p q : Nat) :=
  replicate i 0 ++ (1 :: (replicate (p+1) 4 ++
  (3 :: (replicate j 2 ++ replicate (q+1) 5))))

/-- The hub (if present) lies on side 0. Side 1 is a nonempty rim arc.
Side 0 may have no rim points. -/
def cutWord (i j : Nat) := replicate i 0 ++ replicate (j+1) 1

def walk : Nat → List Nat → List Edge
  | _, [] => []
  | x, y :: l => (x,y) :: walk y l

private theorem walk_same (n x : Nat) (l : List Nat) :
    walk x (replicate n x ++ l) = replicate n (x,x) ++ walk x l := by
  induction n <;> simp_all [List.replicate_succ, walk]

private theorem walk_block (n x y : Nat) (l : List Nat) :
    walk x (replicate (n+1) y ++ l) = (x,y) :: (replicate n (y,y) ++ walk y l) := by
  rw [List.replicate_succ, List.cons_append, walk, walk_same]

private theorem walk_last (n x y : Nat) :
    walk x (replicate (n+1) y) = (x,y) :: replicate n (y,y) := by
  simpa [walk] using walk_block n x y []

theorem word_valid (i j p q : Nat) : Valid .k23 (6 :: word i j p q) := by
  constructor
  · simp [word, labels] <;> grind
  · simp [word, correction]

theorem cutWord_valid (i j : Nat) : Valid .cut (0 :: cutWord i j) := by
  constructor
  · simp [cutWord, labels] <;> grind
  · simp [cutWord, correction]

theorem word_rim (i j p q : Nat) : ∀ e ∈ walk 5 (word i j p q), e ∈ rim .k23 := by
  cases i <;> cases j <;>
    simp only [word, List.replicate_zero, List.nil_append, walk_block, walk_last, walk] <;>
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate] <;>
    simp [rim]

theorem cutWord_rim (i j : Nat) : ∀ e ∈ walk 1 (cutWord i j), e ∈ rim .cut := by
  cases i <;>
    simp only [cutWord, List.replicate_zero, List.nil_append, walk_block, walk_last] <;>
    simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_replicate] <;>
    simp [rim]

def positive (a : Atom) (e : Edge) := L a e != 0

theorem word_positive (i j p q : Nat) :
    (walk 5 (word i j p q)).filter (positive .k23) =
      [(5, if i = 0 then 1 else 0), (1,4), (4,3), (if j = 0 then 3 else 2, 5)] := by
  cases i <;> cases j <;>
    simp only [word, List.replicate_zero, List.nil_append, walk_block, walk_last, walk] <;>
    simp [positive, L, d]

theorem cutWord_positive (i j : Nat) :
    (walk 1 (cutWord i j)).filter (positive .cut) =
      if i = 0 then [] else [(1,0), (0,1)] := by
  cases i <;>
    simp only [cutWord, List.replicate_zero, List.nil_append, walk_block, walk_last] <;>
    simp [positive, L, d]

private theorem pairing_aux {a : Atom} {es : List Edge} (h : ∀ e ∈ es, e ∈ rim a)
    (hp : (es.filter (positive a)).Pairwise fun e f => straight a e f ≠ 0) :
    es.Pairwise fun e f => crossed a e f ≤ straight a e f := by
  apply (List.pairwise_filter.mp hp).imp_of_mem
  intro e f he hf hne
  apply (rim_pair (h e he) (h f hf)).1
  by_cases h1 : L a e = 0
  · exact Or.inl h1
  by_cases h2 : L a f = 0
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (hne (by simp [positive, h1]) (by simp [positive, h2])))

/-- Every pair of distinct positions on the rim has the same optimal
cross pairing, including repeated zero-length transitions. -/
theorem word_pairing (i j p q : Nat) :
    (walk 5 (word i j p q)).Pairwise fun e f => crossed .k23 e f ≤ straight .k23 e f := by
  apply pairing_aux (word_rim i j p q)
  rw [word_positive]
  split <;> split <;> decide

theorem cutWord_pairing (i j : Nat) :
    (walk 1 (cutWord i j)).Pairwise fun e f => crossed .cut e f ≤ straight .cut e f := by
  apply pairing_aux (cutWord_rim i j)
  rw [cutWord_positive]
  split <;> decide

private def metricTest (a : Atom) : Bool :=
  (labels a).all fun x => (labels a).all fun y => (labels a).all fun z =>
    decide (d a x x = 0 ∧ d a x y = d a y x ∧ d a x y ≤ d a x z + d a z y)

set_option maxHeartbeats 4000000 in
private theorem metricTest_ok (a : Atom) : metricTest a = true := by cases a <;> decide +kernel

theorem metric {a : Atom} {x y z : Nat} (hx : x ∈ labels a) (hy : y ∈ labels a)
    (hz : z ∈ labels a) :
    d a x x = 0 ∧ d a x y = d a y x ∧ d a x y ≤ d a x z + d a z y :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (metricTest_ok a) x hx) y hy) z hz)

end K33e.Wheel
