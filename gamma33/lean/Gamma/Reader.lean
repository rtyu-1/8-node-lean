import Gamma.Certificate
import Gamma.Metric
import Lean

/-! Read decimal witnesses as expressions. The only proof term supplied for
the Boolean check is reflexivity on true. The kernel must reduce the full
verification to true, including the cost target computed from the graph. -/
open Lean Elab Tactic
namespace PaperTools.Net.Gamma

private def asList (a : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) a x t)
    (mkApp (mkConst ``List.nil [.zero]) a)

private def arr (a : Expr) (xs : List Expr) : Expr :=
  mkApp2 (mkConst ``Array.mk [.zero]) a (asList a xs)

private def ns (xs : List Nat) := asList (mkConst ``Nat) (xs.map mkRawNatLit)
private def n := mkRawNatLit
private def flag (x : Nat) := mkConst (if x == 1 then ``Bool.true else ``Bool.false)

private def numbers (s : String) : TacticM (List Nat) :=
  (s.splitOn " ").mapM fun part => do
    let some a := part.toNat? | throwError "expected decimal entry"
    return a

private def leaf (xs : List Nat) : TacticM Expr := do
  let make := fun w f => mkApp2 (mkConst ``Proof.leaf) (n w) f
  let basic := fun w f => make w (mkApp (mkConst ``Fact.basic) f)
  match xs with
  | [0,w,x,y,z] => return basic w (mkApp3 (mkConst ``Local.cmi) (n x) (n y) (n z))
  | [1,w,x,y] => return basic w (mkApp2 (mkConst ``Local.mono) (n x) (n y))
  | 2::w::r::x::y::k::js =>
    return basic w (mkApp5 (mkConst ``Local.bal) (flag r) (n x) (n y) (n k) (ns js))
  | 3::w::r::x::y::js =>
    return basic w (mkApp4 (mkConst ``Local.recover) (flag r) (n x) (n y) (ns js))
  | [4,w,r,u,x,y,i] =>
    return make w (mkApp5 (mkConst ``Fact.move) (flag r) (flag u) (n x) (n y) (n i))
  | 5::w::x::y::u::js =>
    return basic w (mkApp4 (mkConst ``Local.io) (n x) (n y) (n u) (ns js))
  | [6,w,u,x,a,b,m] =>
    return basic w (mkApp5 (mkConst ``Local.split) (n u) (n x) (n a) (n b) (n m))
  | _ => throwError "invalid instruction"

private def tree (rows : List (List Nat)) : TacticM Expr := do
  if rows.isEmpty then throwError "empty proof"
  let mut level := (← rows.mapM leaf).toArray
  for _ in [:level.size] do
    if level.size < 2 then break
    let mut next := #[]
    for i in [:level.size/2] do
      next := next.push (mkApp2 (mkConst ``Proof.node) level[2*i]! level[2*i+1]!)
    if level.size % 2 == 1 then next := next.push level.back!
    level := next
  return level[0]!


/-- Reducing large Boolean expressions separately keeps memory usage bounded.
The theorems below compose the checked fragments without repeating a test. -/
theorem appendCuts (l r : Array CutMask) (a : cutTableOK metric l = true)
    (b : cutTableOK metric r = true) : cutTableOK metric (l ++ r) = true := by
  unfold cutTableOK at *
  rw [← Array.all_toList, Array.toList_append,List.all_append,Array.all_toList,Array.all_toList,a,b]
  rfl

theorem appendPerms (l r : Perms) (a : permOK metric l = true)
    (b : permOK metric r = true) : permOK metric (l ++ r) = true := by
  unfold permOK at *
  rw [← Array.all_toList, Array.toList_append,List.all_append,Array.all_toList,Array.all_toList,a,b]
  rfl

theorem joinOK (cs : Array CutMask) (ps : Perms) (l r : Proof)
    (a : l.ok metric cs ps = true) (b : r.ok metric cs ps = true) :
    (Proof.node l r).ok metric cs ps = true := by
  rw [Proof.ok,a,b]
  rfl

elab "gammaData " k:num lo:num len:num : tactic => do
  let input ← IO.FS.readFile "witness.txt"
  let rows ← (((input.trim.splitOn "\n").drop lo.getNat).take len.getNat).mapM numbers
  let goal ← getMainGoal
  match k.getNat with
  | 0 =>
    let cuts ← rows.mapM fun l => do
      let [s,a,b,c,e] := l | throwError "invalid cut"
      return mkApp5 (mkConst ``CutMask.mk) (n s) (n a) (n b) (n c) (n e)
    goal.assign (arr (mkConst ``CutMask) cuts)
  | 1 =>
    let ps := rows.map fun p => arr (mkConst ``Nat) (p.map n)
    goal.assign (arr (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)) ps)
  | 2 => goal.assign (← tree rows)
  | _ => throwError "bad instruction section"
  replaceMainGoal []

end PaperTools.Net.Gamma
