import RayCatalog
import Lean
open Lean Elab Tactic
namespace PaperTools.Net.Ray
def encNats (ns : List Nat) : Expr :=
  ns.foldr (fun n t => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) t)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

def encBool (b : Nat) : Expr := mkConst (if b == 1 then ``Bool.true else ``Bool.false)

def encLeaf (n : Nat) (row : String) : TacticM Expr := do
  let nums := (row.splitOn " ").map fun s => s.toNat!
  let make := fun w f => mkApp2 (mkConst ``ProofTree.leaf) (mkRawNatLit w) f
  match nums with
  | [0,w,x,y,z] => return make w (mkApp3 (mkConst ``Fact.cmi) (mkRawNatLit x) (mkRawNatLit y) (mkRawNatLit z))
  | 1::w::q::xs => return make w (mkApp3 (mkConst ``Fact.recs) (encNats (xs.take n)) (mkRawNatLit q) (encNats (xs.drop n)))
  | 2::w::r::x::y::us => return make w (mkApp4 (mkConst ``Fact.eq) (mkRawNatLit x) (mkRawNatLit y) (encNats us) (encBool r))
  | 3::w::r::x::y::k::js => return make w (mkApp5 (mkConst ``Fact.bal) (mkRawNatLit x) (mkRawNatLit y) (mkRawNatLit k) (encNats js) (encBool r))
  | _ => throwError "bad row"

def encTree (n : Nat) (lines : List String) : TacticM Expr := do
  let mut leaves := (← lines.mapM (encLeaf n)).toArray
  for _ in [:leaves.size] do
    if leaves.size < 2 then break
    let mut next := #[]
    for i in [:leaves.size/2] do
      next := next.push (mkApp2 (mkConst ``ProofTree.node) leaves[2*i]! leaves[2*i+1]!)
    if leaves.size % 2 == 1 then next := next.push leaves.back!
    leaves := next
  return leaves[0]!


def fromVector (n : Nat) (ds : Array Nat) : NCC41.Metric :=
  (Entry.mk ds 0 0 0 (.leaf 0 (.cmi 0 0 0))).metric n

theorem entryProof (n : Nat) (w : ProofTree) (m e d : Nat) (ds : Array Nat)
    (lo : Nat.ble 4 n = true) (hi : Nat.ble n 8 = true)
    (ok : Entry.check ⟨ds,m,e,d,w⟩ n = true) : Done n [fromVector n ds] :=
  Entry.checked (Entry.mk ds m e d w) (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi) ok

elab "rayCheck " n:num p:str : tactic => do
  let input ← IO.FS.readFile p.getString
  let row :: rows := input.trim.splitOn "\n" | throwError "missing packet"
  let d :: m :: e :: ds := (row.splitOn " ").map (·.toNat!) | throwError "header"
  let w ← encTree n.getNat rows
  let dsExpr := mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Nat) (encNats ds)
  let pf := mkApp6 (mkConst ``entryProof) (mkRawNatLit n.getNat) w
    (mkRawNatLit m) (mkRawNatLit e) (mkRawNatLit d) dsExpr
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let g ← getMainGoal
  g.assign (mkApp3 pf yes yes yes)
  replaceMainGoal []
end PaperTools.Net.Ray
