import K33e.Wheel.WheelBands
import K33e.Wheel.WheelSum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! A single finite nonnegative atom decomposition valid simultaneously
for all pairs in a finite list of points on a circle or a theta graph. -/

namespace K33e.Wheel.Theta
noncomputable section

variable {V : Type}

def terms (a : Atom) (label : ℝ → V → Nat) (bs : List Band) : List (Term V ℝ) :=
  bs.map fun p => ⟨p.2 - p.1, a, label p.2⟩

theorem terms_sum (a : Atom) (label : ℝ → V → Nat) (bs : List Band) (x y : V) :
    sumDist (terms a label bs) x y =
    weighted bs (fun t => (d a (label t x) (label t y) : ℝ)) := by
  induction bs with
  | nil => simp [terms, sumDist, weighted]
  | cons p bs ih =>
    rw [terms, List.map_cons, sumDist, blend, distance, ← terms, ih]
    simp [weighted]

theorem terms_nonneg (a : Atom) (label : ℝ → V → Nat) (xs : List ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∀ t ∈ terms a label (bands xs 0 m), 0 ≤ t.cost := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  exact sub_nonneg.mpr (bands_valid xs hm p hp).2.1

theorem sum_append (l r : List (Term V ℝ)) (x y : V) :
    sumDist (l ++ r) x y = sumDist l x y + sumDist r x y := by
  induction l with
  | nil => simp [sumDist]
  | cons t l ih =>
    simp only [List.cons_append, sumDist, blend, ih, add_assoc]

def circleTerms (vs : List V) (a : ℝ) (f : V → ℝ) :=
  terms .cut (fun t x => cutLabel a (f x) t)
    (bands (vs.map fun x => residue a (f x)) 0 a)

theorem circle_expansion (vs : List V) (a : ℝ) (f : V → ℝ) (ha : 0 ≤ a)
    (bounds : ∀ x ∈ vs, 0 ≤ f x ∧ f x ≤ 2*a) :
    (∀ t ∈ circleTerms vs a f, 0 ≤ t.cost) ∧
    (∀ x ∈ vs, ∀ y ∈ vs, sumDist (circleTerms vs a f) x y = circleDist a (f x) (f y)) := by
  refine ⟨terms_nonneg _ _ _ ha, ?_⟩
  intro x hx y hy
  rw [circleTerms, terms_sum]
  exact circle_sum (bounds x hx).1 (bounds x hx).2 (bounds y hy).1 (bounds y hy).2
    (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)

structure Arms (V : Type) where
  m : ℝ
  a : Fin 3 → ℝ
  i : V → Fin 3
  x : V → ℝ
  hm : 0 ≤ m
  ha : ∀ j, 0 ≤ a j
  bounds : ∀ v, OnArm (2*m) (a (i v)) (x v)

namespace Arms

variable (A : Arms V)

def dist (v w : V) :=
  if A.i v = A.i w then along (2*A.m) (A.a (A.i v)) (A.x v) (A.x w)
  else across (2*A.m) (A.a (A.i v)) (A.a (A.i w)) (A.x v) (A.x w)

def z (v : V) := clip (2*A.m) (A.a (A.i v)) (A.x v)

def coord (j : Fin 3) (v : V) :=
  if j = A.i v then circlePos (2*A.m) (A.a j) (A.x v) else 0

def regular (v w : V) :=
  if A.i v = A.i w then |A.z v - A.z w|
  else min (A.z v + A.z w) (2*(2*A.m) - A.z v - A.z w)

def arc (j : Fin 3) (v w : V) :=
  circleDist (A.a j) (A.coord j v) (A.coord j w)

theorem coord_bounds (j : Fin 3) (v : V) : 0 ≤ A.coord j v ∧ A.coord j v ≤ 2*A.a j := by
  unfold coord
  split
  · rename_i e
    rw [e]
    exact circle_bounds (A.bounds v)
  · exact ⟨le_rfl, by linarith [A.ha j]⟩

theorem arc_zero {j : Fin 3} {v w : V} (hv : j ≠ A.i v) (hw : j ≠ A.i w) :
    A.arc j v w = 0 := by
  simp [arc, coord, hv, hw, circleDist, min_eq_left (by linarith [A.ha j] : 0 ≤ 2*A.a j)]

theorem split_branches (v w : V) :
    A.dist v w = A.regular v w + A.arc 0 v w + A.arc 1 v w + A.arc 2 v w := by
  have hv := A.bounds v
  have hw := A.bounds w
  have off (j : Fin 3) : circleDist (A.a j) 0 0 = 0 := by
    simp [circleDist, min_eq_left (by linarith [A.ha j] : 0 ≤ 2*A.a j)]
  have swap (a x : ℝ) : circleDist a 0 x = circleDist a x 0 := by
    rw [circleDist, circleDist, abs_sub_comm]
  unfold dist regular z arc coord
  by_cases eq : A.i v = A.i w
  · rw [if_pos eq, if_pos eq]
    rw [eq] at hv ⊢
    rw [along_split hv hw]
    generalize A.i w = i
    fin_cases i <;> simp [off]
  · rw [if_neg eq, if_neg eq, across_split hv hw]
    generalize A.i v = i at eq ⊢
    generalize A.i w = j at eq ⊢
    fin_cases i <;> fin_cases j <;> simp [off, swap] at eq ⊢ <;> ring

def equalTerms (vs : List V) :=
  terms .k23 (fun t v => armLabel A.m (A.i v) (A.z v) t)
    (bands (vs.map fun v => depth A.m (A.z v)) 0 A.m)

def allTerms (vs : List V) :=
  A.equalTerms vs ++ circleTerms vs (A.a 0) (A.coord 0) ++
    circleTerms vs (A.a 1) (A.coord 1) ++ circleTerms vs (A.a 2) (A.coord 2)

theorem regular_expansion (vs : List V) :
    (∀ t ∈ A.equalTerms vs, 0 ≤ t.cost) ∧
    (∀ v ∈ vs, ∀ w ∈ vs, sumDist (A.equalTerms vs) v w = A.regular v w) := by
  refine ⟨terms_nonneg _ _ _ A.hm, ?_⟩
  intro v hv w hw
  rw [equalTerms, terms_sum]
  have bv : 0 ≤ A.z v ∧ A.z v ≤ 2*A.m := clip_bounds (A.bounds v)
  have bw : 0 ≤ A.z w ∧ A.z w ≤ 2*A.m := clip_bounds (A.bounds w)
  exact equal_arm_sum (A.i v) (A.i w) bv.1 bv.2 bw.1 bw.2
    (List.mem_map_of_mem hv) (List.mem_map_of_mem hw)

theorem expansion (vs : List V) :
    (∀ t ∈ A.allTerms vs, 0 ≤ t.cost) ∧
    (∀ v ∈ vs, ∀ w ∈ vs, sumDist (A.allTerms vs) v w = A.dist v w) := by
  have e := A.regular_expansion vs
  have c (j) := circle_expansion vs (A.a j) (A.coord j) (A.ha j) (fun v _ => A.coord_bounds j v)
  constructor
  · simp only [allTerms, List.forall_mem_append]
    exact ⟨⟨⟨e.1,(c 0).1⟩,(c 1).1⟩,(c 2).1⟩
  · intro v hv w hw
    rw [allTerms, sum_append, sum_append, sum_append, e.2 v hv w hw,
      (c 0).2 v hv w hw, (c 1).2 v hv w hw, (c 2).2 v hv w hw, A.split_branches]
    rfl

end Arms
end
end K33e.Wheel.Theta
