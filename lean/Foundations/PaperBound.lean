import Std

namespace NCC41.Paper
open Lean.Grind
def bitVal {M : Type} [CommRing M] (b : Bool) : M := if b then 1 else 0
end NCC41.Paper

/-!
# The contraction bound

An account is a linear expression evaluated at an arbitrary table of
directional charges. The concluding balance must hold for every table,
so terms can be paired across cycles and their weights can be split.
Only the soundness proof specializes the table to conditional entropies.
-/

namespace NCC41.Paper.Bound
open Lean.Grind Std

noncomputable section

abbrev Bits := Nat → Bool
abbrev Table (M : Type) := Nat → List Nat → Bits → M
abbrev Account (M : Type) := Table M → M
def off : Bits := fun _ => false

variable {M : Type} [CommRing M]

def bill (ids : List Nat) (b r : Nat → M) : M :=
  (ids.map fun i => b i * r i).sum

def flag (K : Bits) : Nat → M := fun i => bitVal (K i)
def changeBy (K L : Bits) : Nat → M := fun i => flag L i - flag K i

theorem bill_zero (I : List Nat) (r : Nat → M) :
    bill I (fun _ => 0) r = 0 := by
  induction I with
  | nil => rfl
  | cons i l ih =>
    simp only [bill, List.map_cons, List.sum_cons, Semiring.zero_mul,
      AddCommMonoid.zero_add] at ih ⊢
    exact ih

theorem bill_add (I : List Nat) (b c r : Nat → M) :
    bill I (fun i => b i + c i) r = bill I b r + bill I c r := by
  induction I with
  | nil => simp only [bill, List.map_nil, List.sum_nil]; grind
  | cons i l ih =>
    simp only [bill, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem bill_mul (I : List Nat) (w : M) (b r : Nat → M) :
    bill I (fun i => w * b i) r = w * bill I b r := by
  induction I with
  | nil => simp only [bill, List.map_nil, List.sum_nil, Semiring.mul_zero]
  | cons i l ih =>
    simp only [bill, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem bill_delta (I : List Nat) (K L : Bits) (r : Nat → M) :
    bill I (changeBy K L) r = bill I (flag L) r - bill I (flag K) r := by
  induction I with
  | nil => simp only [bill, List.map_nil, List.sum_nil]; grind
  | cons i l ih =>
    simp only [bill, changeBy, List.map_cons, List.sum_cons] at ih ⊢
    grind

def joint (F : List Nat) (K : Bits) : Account M :=
  fun q => (F.map fun d => q d F K).sum

/-- The child graph is indexed by its surviving directions. Both
orientations of a link have the same price. This representation keeps
parallel links distinct. -/
structure Child (M : Type) where
  dirs : List Nat
  block : Nat → Nat
  boundary : Nat → List Nat
  price : Nat → M
  coeff : Nat → M

def charge (a : Child M) (sender receiver : Nat → Nat) (K L : Bits) : Account M :=
  fun q => (a.dirs.map fun d =>
    a.price d * (q d (a.boundary (a.block (receiver d))) K -
                 q d (a.boundary (a.block (sender d))) L)).sum

def selected (K L : Bits) (r : Nat → M) : Nat → M :=
  fun i => changeBy K L i * r i

theorem selected_cost (I : List Nat) (K L : Bits) (a : Child M) (r : Nat → M) :
    bill I (fun i => a.coeff i * changeBy K L i) r =
    bill I a.coeff (selected K L r) := by
  unfold bill selected
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  grind

structure Link (M : Type) where
  dirs : List Nat
  price : M
  valid : dirs.Nodup

def initial (edges : List (Link M)) : Account M :=
  fun q => (edges.map fun e => e.price * joint e.dirs off q).sum
def capacityCost (edges : List (Link M)) (c : Link M → M) : M :=
  (edges.map fun e => e.price * c e).sum

end
end NCC41.Paper.Bound
