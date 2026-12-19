import K33e.Recognition.Machine

/-!
# The recognition program

A size cutoff is followed by one width test and a short-circuit search
through a fixed list of minor tests. The stream, RAM steps and control
operations are charged separately. We count one unit per input probe,
record copied, RAM instruction and branch dispatch, up to fixed factors.
-/

namespace K33e.Recognition
open RAM

/-- True means that the stream contains more records than the budget.
Even the last probe (including an end-of-stream test) is charged. -/
def overflow : ℕ → List Arc → Bool × ℕ
  | _, [] => (false, 1)
  | 0, _ :: _ => (true, 1)
  | k + 1, _ :: tail =>
    let r := overflow k tail
    (r.1, r.2 + 1)

theorem overflow_spec (k : ℕ) (xs : List Arc) :
    ((overflow k xs).1 = true ↔ k < xs.length) ∧ (overflow k xs).2 ≤ k + 1 := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [overflow]
  | succ k ih =>
    cases xs with
    | nil => simp [overflow]
    | cons a xs =>
      simpa only [overflow, List.length_cons, Nat.succ_lt_succ_iff, Nat.add_le_add_iff_right]
        using ih xs

def search (x : Data) : List Machine → Option Bool × ℕ
  | [] => (some false, 1)
  | p :: ps =>
    let r := p.run x
    match r.1 with
    | some false =>
      let tail := search x ps
      (tail.1, r.2 + 1 + tail.2)
    | result => (result, r.2 + 1)

def allowance : List Machine → ℕ
  | [] => 1
  | p :: ps => p.clock + 1 + allowance ps

theorem search_bound (x : Data) (ps : List Machine) :
    (search x ps).2 ≤ allowance ps * (x.n + 1) := by
  induction ps with
  | nil => simp [search, allowance]
  | cons p ps ih =>
    have current := p.bound x
    rw [allowance, Nat.add_mul, Nat.add_mul, Nat.one_mul, search]
    dsimp only
    split <;> dsimp only <;> omega

/-- All parameters are finite data fixed before seeing the input. -/
structure Program where
  w : ℕ
  widthTest : Machine
  tests : List Machine
deriving Repr

def Program.run (p : Program) (x : Input) : Option Bool × ℕ :=
  let scan := overflow (2 * p.w * x.n) x.arcs
  if scan.1 then (some true, scan.2 + 1)
  else
    let y := x.materialize
    let width := p.widthTest.run y
    let spent := scan.2 + 1 + y.arcs.size + 1 + width.2 + 1
    match width.1 with
    | some false => (some true, spent)
    | some true =>
      let hit := search y p.tests
      (hit.1, spent + hit.2)
    | none => (none, spent)

def Program.constant (p : Program) : ℕ :=
  4 * p.w + 4 + p.widthTest.clock + allowance p.tests

/-- This bound holds even for malformed streams or timed-out subroutines. -/
theorem Program.time (p : Program) (x : Input) :
    (p.run x).2 ≤ p.constant * (x.n + 1) := by
  have h := overflow_spec (2 * p.w * x.n) x.arcs
  have w := p.widthTest.bound x.materialize
  have t := search_bound x.materialize p.tests
  change (p.widthTest.run x.materialize).2 ≤ p.widthTest.clock * (x.n + 1) at w
  change (search x.materialize p.tests).2 ≤ allowance p.tests * (x.n + 1) at t
  have cost : p.constant * (x.n + 1) =
      2 * p.w * x.n + 2 * p.w * x.n + 4 * p.w + 4 * x.n + 4 +
      p.widthTest.clock * (x.n + 1) + allowance p.tests * (x.n + 1) := by
    unfold Program.constant
    ring
  rw [cost, Program.run]
  dsimp only
  split
  · dsimp only; omega
  · next no =>
    have size : x.materialize.arcs.size ≤ 2 * p.w * x.n := by
      simpa [Input.materialize] using Nat.le_of_not_gt (mt h.1.mpr no)
    split <;> dsimp only <;> omega

theorem Program.linear (p : Program) :
    ∃ C : ℕ, ∀ x : Input, 0 < x.n → (p.run x).2 ≤ C * x.n := by
  refine ⟨p.constant * 2, fun x pos => (p.time x).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end K33e.Recognition
