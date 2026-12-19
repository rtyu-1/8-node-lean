import K33e.Small.FiveSpan

/-!
# Integer protection witnesses for the 25 generators

Each listed hole has unit weight. The computation uses explicit Boolean
membership, and is transferred to arbitrary ordered fields in Five.lean.
-/
namespace K33e.Five
open Protection

def pick {A : Type} [OfNat A 0] (x : Ten A) (u v : Node) : A :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => x.a
  | 0, 2 | 2, 0 => x.b
  | 0, 3 | 3, 0 => x.c
  | 0, 4 | 4, 0 => x.d
  | 1, 2 | 2, 1 => x.e
  | 1, 3 | 3, 1 => x.f
  | 1, 4 | 4, 1 => x.g
  | 2, 3 | 3, 2 => x.h
  | 2, 4 | 4, 2 => x.i
  | 3, 4 | 4, 3 => x.j
  | _, _ => 0

def nodes : List Node := [0,1,2,3,4]

def subsets : List Node → List (List Node)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (List.cons x)

structure Atom where
  k : Int
  holes : List (List Node)

namespace Atom

def count (a : Atom) (test : List Node → Bool) : Int :=
  total (fun h => if test h then 1 else 0) a.holes

def tax (a : Atom) (x : Node) := a.count (fun h => h.contains x) - a.k

def credit (a : Atom) (xs : List Node) :=
  a.count (fun h => xs.any (fun x => h.contains x)) - a.k - total a.tax xs

def pair (a : Atom) (x y : Node) :=
  a.k - a.count (fun h => h.contains x && h.contains y)

def valid (a : Atom) (d : Ten Int) : Bool :=
  nodes.all (fun x => decide (0 ≤ a.tax x) &&
    nodes.all (fun y => decide (x = y) || decide (a.pair x y = pick d x y))) &&
  (subsets nodes).all (fun xs => xs.all (fun x => xs.all (fun y =>
    decide (pick d x y ≤ a.credit xs))))

end Atom

/- The first fifteen rows are cuts. The ten remaining rows are the
two-by-three bipartitions, with one hole per cross pair. -/
def atom : Nat → Atom
  | 54 => ⟨1, [[4], [0, 1, 2, 3]]⟩
  | 41 => ⟨1, [[3], [0, 1, 2, 4]]⟩
  | 51 => ⟨1, [[3, 4], [0, 1, 2]]⟩
  | 29 => ⟨1, [[2], [0, 1, 3, 4]]⟩
  | 55 => ⟨1, [[2, 4], [0, 1, 3]]⟩
  | 43 => ⟨1, [[2, 3], [0, 1, 4]]⟩
  | 49 => ⟨1, [[0, 1], [2, 3, 4]]⟩
  | 16 => ⟨1, [[1], [0, 2, 3, 4]]⟩
  | 56 => ⟨1, [[1, 4], [0, 2, 3]]⟩
  | 44 => ⟨1, [[1, 3], [0, 2, 4]]⟩
  | 53 => ⟨1, [[0, 2], [1, 3, 4]]⟩
  | 33 => ⟨1, [[1, 2], [0, 3, 4]]⟩
  | 57 => ⟨1, [[0, 3], [1, 2, 4]]⟩
  | 45 => ⟨1, [[0, 4], [1, 2, 3]]⟩
  | 23 => ⟨1, [[0], [1, 2, 3, 4]]⟩
  | 81 => ⟨2, [[0, 1], [0, 2], [0, 3], [4, 1], [4, 2], [4, 3]]⟩
  | 88 => ⟨2, [[0, 1], [0, 2], [0, 4], [3, 1], [3, 2], [3, 4]]⟩
  | 96 => ⟨2, [[1, 0], [1, 3], [1, 4], [2, 0], [2, 3], [2, 4]]⟩
  | 97 => ⟨2, [[0, 1], [0, 3], [0, 4], [2, 1], [2, 3], [2, 4]]⟩
  | 89 => ⟨2, [[1, 0], [1, 2], [1, 4], [3, 0], [3, 2], [3, 4]]⟩
  | 82 => ⟨2, [[1, 0], [1, 2], [1, 3], [4, 0], [4, 2], [4, 3]]⟩
  | 95 => ⟨2, [[0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4]]⟩
  | 83 => ⟨2, [[2, 0], [2, 1], [2, 4], [3, 0], [3, 1], [3, 4]]⟩
  | 90 => ⟨2, [[2, 0], [2, 1], [2, 3], [4, 0], [4, 1], [4, 3]]⟩
  | 98 => ⟨2, [[3, 0], [3, 1], [3, 2], [4, 0], [4, 1], [4, 2]]⟩
  | _ => ⟨0, []⟩

set_option maxHeartbeats 6000000 in
theorem checked_atoms : rays30.all (fun i => (atom i).valid (table i)) := by
  decide +kernel

end K33e.Five
