import K33e.Routing.Farkas

/-!
# Checking a ten-coordinate cone by dual elimination

The coordinates are the ten unordered pairs on five vertices. Each
constraint cuts a cone by a homogeneous half-space. For every pair of
opposite slacks, a certificate expresses the boundary vector as an integer
sum of retained generators. A functional positive on the new generators
can then be adjusted by a nonnegative multiple of the constraint so that
it is positive on all old generators. The argument works over any ordered
field, while all certificate checks use integer arithmetic.
-/
namespace K33e.Five
open Lean.Grind

structure Ten (A : Type) where
  a : A
  b : A
  c : A
  d : A
  e : A
  f : A
  g : A
  h : A
  i : A
  j : A
  deriving DecidableEq

namespace Ten

variable {A : Type}

def zero [OfNat A 0] : Ten A := ⟨0,0,0,0,0,0,0,0,0,0⟩

def plus [Add A] (x y : Ten A) : Ten A :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e, x.f+y.f, x.g+y.g, x.h+y.h, x.i+y.i, x.j+y.j⟩

def scale [Mul A] (t : A) (x : Ten A) : Ten A :=
  ⟨t*x.a, t*x.b, t*x.c, t*x.d, t*x.e, t*x.f, t*x.g, t*x.h, t*x.i, t*x.j⟩

def dot [Mul A] [Add A] (x y : Ten A) : A :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e +
  x.f*y.f + x.g*y.g + x.h*y.h + x.i*y.i + x.j*y.j

attribute [local instance] Ring.intCast

variable {R : Type} [Field R]

def cast (x : Ten Int) : Ten R :=
  ⟨x.a,x.b,x.c,x.d,x.e,x.f,x.g,x.h,x.i,x.j⟩

theorem dot_symm (x y : Ten R) : dot x y = dot y x := by
  simp only [dot]; grind only

theorem dot_zero (y : Ten R) : dot zero y = 0 := by
  simp only [dot, zero, Semiring.zero_mul, Semiring.add_zero]

theorem dot_plus (x y z : Ten R) : dot (plus x y) z = dot x z + dot y z := by
  simp only [dot, plus]; grind only

theorem dot_scale (t : R) (x y : Ten R) : dot (scale t x) y = t * dot x y := by
  simp only [dot, scale]; grind only

theorem cast_zero : cast (R := R) zero = zero := by simp only [zero, cast, Ring.intCast_zero]

theorem cast_plus (x y : Ten Int) : cast (R := R) (plus x y) = plus (cast x) (cast y) := by
  simp only [plus, cast, Ring.intCast_add]

theorem cast_scale (n : Int) (x : Ten Int) :
    cast (R := R) (scale n x) = scale (n : R) (cast x) := by
  simp only [scale, cast, Ring.intCast_mul]

theorem cast_dot (x y : Ten Int) : (dot x y : Int) = dot (cast (R := R) x) (cast y) := by
  simp only [dot, cast, Ring.intCast_add, Ring.intCast_mul]

end Ten

open Ten
attribute [local instance] Ring.intCast

abbrev Table := Nat → Ten Int

def combine (tab : Table) : List Nat → Ten Int
  | [] => zero
  | i :: ids => plus (tab i) (combine tab ids)

def boundary (h p n : Ten Int) : Ten Int :=
  plus (scale (-dot h n) p) (scale (dot h p) n)

def opposite (tab : Table) (h : Ten Int) (ids : List Nat) : List (Nat × Nat) :=
  (ids.filter (fun i => decide (0 < dot h (tab i)))).flatMap fun i =>
    (ids.filter (fun j => decide (dot h (tab j) < 0))).map fun j => (i,j)

def replay (tab : Table) (h : Ten Int) (next : List Nat) :
    List (Nat × Nat) → List (List Nat) → Bool
  | [], [] => true
  | (i,j) :: pairs, cert :: rest =>
    cert.all (fun k => next.contains k) &&
      decide (combine tab cert = boundary h (tab i) (tab j)) &&
      replay tab h next pairs rest
  | _, _ => false

def check (tab : Table) (h : Ten Int) (prev next : List Nat) (data : List (List Nat)) : Bool :=
  prev.all (fun i => decide (dot h (tab i) < 0) || next.contains i) &&
  replay tab h next (opposite tab h prev) data

private theorem replay_sound {tab : Table} {h : Ten Int} {next : List Nat}
    {pairs : List (Nat × Nat)} {data : List (List Nat)} {i j : Nat}
    (ok : replay tab h next pairs data) (mem : (i,j) ∈ pairs) :
    ∃ cert : List Nat, (∀ k ∈ cert, k ∈ next) ∧ combine tab cert = boundary h (tab i) (tab j) := by
  induction pairs generalizing data with
  | nil => contradiction
  | cons pair pairs ih =>
    obtain ⟨p,n⟩ := pair
    cases data with
    | nil => contradiction
    | cons c cs =>
      simp only [replay, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.contains_iff_mem] at ok
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        exact ⟨c, ok.1.1, ok.1.2⟩
      · exact ih ok.2 mem

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

def Positive (tab : Table) (ids : List Nat) (y : Ten R) : Prop :=
  ∀ i ∈ ids, 0 ≤ dot y (cast (tab i))

def Spans (tab : Table) (ids : List Nat) (d : Ten R) : Prop :=
  ∀ y, Positive tab ids y → 0 ≤ dot y d

private theorem sum_nonneg {tab : Table} {ids : List Nat} {y : Ten R}
    (pos : Positive tab ids y) {xs : List Nat} (sub : ∀ i ∈ xs, i ∈ ids) :
    0 ≤ dot (cast (combine tab xs)) y := by
  induction xs with
  | nil => rw [combine, cast_zero, dot_zero]; exact Std.le_refl _
  | cons i xs ih =>
    rw [combine, cast_plus, dot_plus, dot_symm _ y]
    have a := pos i (sub i (.head _))
    have b := ih (fun j hj => sub j (.tail _ hj))
    grind only

/-- Pull a linear functional back across one cut. -/
theorem Spans.cut {tab : Table} {prev : List Nat} {d : Ten R}
    (base : Spans tab prev d) (h : Ten Int) (next : List Nat) (data : List (List Nat))
    (ok : check tab h prev next data) (hd : 0 ≤ dot (cast h) d) : Spans tab next d := by
  intro y hy
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at ok
  let a := fun i => ((dot h (tab i) : Int) : R)
  let b := fun i => dot y (cast (tab i))
  have kept : ∀ i ∈ prev, 0 ≤ a i → 0 ≤ b i := by
    intro i hi hnonneg
    rcases ok.1 i hi with neg | new
    · have h' := OrderedRing.le_of_intCast_le_intCast (R := R) 0 (dot h (tab i))
        (by rw [Ring.intCast_zero]; exact hnonneg)
      omega
    · exact hy i new
  have cross : ∀ i ∈ prev, ∀ j ∈ prev, 0 < a i → a j < 0 →
      0 ≤ -(a j) * b i + a i * b j := by
    intro i hi j hj pos neg
    have ip := OrderedRing.lt_of_intCast_lt_intCast (R := R) 0 (dot h (tab i))
      (by rw [Ring.intCast_zero]; exact pos)
    have jn := OrderedRing.lt_of_intCast_lt_intCast (R := R) (dot h (tab j)) 0
      (by rw [Ring.intCast_zero]; exact neg)
    have mem : (i,j) ∈ opposite tab h prev := by
      simp only [opposite, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨i, ⟨hi, ip⟩, j, ⟨hj, jn⟩, rfl⟩
    obtain ⟨xs, sub, eq⟩ := replay_sound ok.2 mem
    have l := sum_nonneg hy sub
    rw [eq, boundary, cast_plus, cast_scale, cast_scale, dot_plus, dot_scale, dot_scale,
      Ring.intCast_neg, dot_symm _ y, dot_symm (cast (tab j)) y] at l
    exact l
  obtain ⟨t, ht, all⟩ := LP.one_variable prev a b kept cross
  have hpos : Positive tab prev (plus y (scale (-t) (cast h))) := by
    intro i hi
    rw [dot_plus, dot_scale, ← cast_dot]
    have q := all i hi
    unfold a b at q
    rw [Ring.neg_mul, CommSemiring.mul_comm t]
    grind only
  have l := base _ hpos
  rw [dot_plus, dot_scale, Ring.neg_mul] at l
  have q := OrderedRing.mul_nonneg ht hd
  grind only

def units (A : Type) [OfNat A 0] [OfNat A 1] : List (Ten A) :=
  [⟨1,0,0,0,0,0,0,0,0,0⟩, ⟨0,1,0,0,0,0,0,0,0,0⟩, ⟨0,0,1,0,0,0,0,0,0,0⟩,
   ⟨0,0,0,1,0,0,0,0,0,0⟩, ⟨0,0,0,0,1,0,0,0,0,0⟩, ⟨0,0,0,0,0,1,0,0,0,0⟩,
   ⟨0,0,0,0,0,0,1,0,0,0⟩, ⟨0,0,0,0,0,0,0,1,0,0⟩, ⟨0,0,0,0,0,0,0,0,1,0⟩,
   ⟨0,0,0,0,0,0,0,0,0,1⟩]

theorem spans_units (tab : Table) (ids : List Nat) (d : Ten R)
    (e : ids.map tab = units Int)
    (nonneg : 0 ≤ d.a ∧ 0 ≤ d.b ∧ 0 ≤ d.c ∧ 0 ≤ d.d ∧ 0 ≤ d.e ∧
      0 ≤ d.f ∧ 0 ≤ d.g ∧ 0 ≤ d.h ∧ 0 ≤ d.i ∧ 0 ≤ d.j) :
    Spans tab ids d := by
  intro y hy
  have u : ∀ x ∈ units Int, 0 ≤ dot y (cast x) := by
    intro x hx
    rw [← e] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hy i hi
  simp only [units, List.forall_mem_cons, dot, Ten.cast, Ring.intCast_zero, Ring.intCast_one,
    Semiring.mul_zero, Semiring.mul_one, Semiring.add_zero, AddCommMonoid.zero_add] at u
  obtain ⟨p,q,r,s,t,v,w,x,z,a,_⟩ := u
  obtain ⟨p',q',r',s',t',v',w',x',z',a'⟩ := nonneg
  have l₀ := OrderedRing.mul_nonneg p p'
  have l₁ := OrderedRing.mul_nonneg q q'
  have l₂ := OrderedRing.mul_nonneg r r'
  have l₃ := OrderedRing.mul_nonneg s s'
  have l₄ := OrderedRing.mul_nonneg t t'
  have l₅ := OrderedRing.mul_nonneg v v'
  have l₆ := OrderedRing.mul_nonneg w w'
  have l₇ := OrderedRing.mul_nonneg x x'
  have l₈ := OrderedRing.mul_nonneg z z'
  have l₉ := OrderedRing.mul_nonneg a a'
  unfold dot
  grind only

private def sum (tab : Table) (f : Nat → R) : List Nat → Ten R
  | [] => zero
  | i :: ids => plus (scale (f i) (cast (tab i))) (sum tab f ids)

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem dot_sum (tab : Table) (f : Nat → R) (ids : List Nat) (y : Ten R) :
    dot (sum tab f ids) y = LP.bill ids (fun i => dot y (cast (tab i))) f := by
  induction ids with
  | nil => rw [sum, dot_zero]; rfl
  | cons i ids ih =>
    rw [sum, dot_plus, dot_scale, dot_symm _ y, ih, LP.bill, CommSemiring.mul_comm (f i)]

private def equations (tab : Table) (d : Ten R) : LP.Rows R Nat (Ten R) where
  a := fun y i => dot y (cast (tab i))
  b := fun y => dot y d
  mix := fun a x b y => plus (scale a x) (scale b y)
  mix_a := by intros; rw [dot_plus, dot_scale, dot_scale]
  mix_b := by intros; rw [dot_plus, dot_scale, dot_scale]

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem eq_of_units (x y : Ten R)
    (h : ∀ w ∈ units R, dot w x = dot w y) : x = y := by
  cases x
  cases y
  simp only [units, List.forall_mem_cons, dot, Semiring.zero_mul, Semiring.one_mul,
    Semiring.add_zero, AddCommMonoid.zero_add] at h
  grind only

/-- Farkas turns the dual positivity test into a conic decomposition.
This statement consumes the decomposition immediately in any cone C. -/
theorem Spans.in_cone {tab : Table} {ids : List Nat} {d : Ten R}
    (h : Spans tab ids d) (C : Ten R → Prop)
    (cz : C zero)
    (step : ∀ x y t, C x → C y → 0 ≤ t → C (plus (scale t x) y))
    (gens : ∀ i ∈ ids, C (cast (tab i))) : C d := by
  let test := units R ++ (units R).map (scale (-1))
  rcases (equations tab d).alternative ids test (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
    with ⟨f, hf, rows⟩ | ⟨y, _, hy, neg⟩
  · have le : ∀ w ∈ test, dot w (sum tab f ids) ≤ dot w d := by
      intro w hw
      rw [dot_symm, dot_sum]
      exact rows w hw
    have eq : sum tab f ids = d := by
      apply eq_of_units
      intro w hw
      have low := le w (List.mem_append.mpr (.inl hw))
      have high := le (scale (-1) w) (List.mem_append.mpr (.inr (List.mem_map_of_mem hw)))
      rw [dot_scale, dot_scale] at high
      grind only
    rw [← eq]
    clear h eq rows le
    induction ids with
    | nil => exact cz
    | cons i ids ih =>
      exact step _ _ _ (gens i (.head _)) (ih (fun j hj => gens j (.tail _ hj))) (hf i)
  · exact False.elim (Preorder.not_ge_of_lt neg (h y hy))

end K33e.Five
