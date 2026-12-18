import RayPacked
import KernelRead
import RayStream
open Lean Elab Tactic
namespace PaperTools.Net.Ray.Packed

def check (n : Nat) (ds : Array Nat) (M E d table bits : Nat) (t : Block) (js : List Nat) : Bool :=
  match NCC41.Metric.make n ds with
  | .error _ => false
  | .ok m => (m.route == "entropy") && verify m M E d table bits t js

theorem packedProof (n : Nat) (ds : Array Nat) (M E d table bits : Nat) (t : Block) (js : List Nat)
    (lo : Nat.ble 4 n = true) (hi : Nat.ble n 8 = true)
    (ok : check n ds M E d table bits t js = true) : Done n [fromVector n ds] := by
  unfold check at ok
  unfold fromVector Entry.metric
  cases he : NCC41.Metric.make n ds with
  | error e => rw [he] at ok; contradiction
  | ok m =>
    rw [he] at ok
    obtain ⟨ord,valid⟩ := NCC41.Metric.make_sound he
    apply Done.singleton ord
    have many : 4 ≤ n := Nat.le_of_ble_eq_true lo
    have bound : n ≤ 8 := Nat.le_of_ble_eq_true hi
    rw [← ord] at many bound
    obtain ⟨route,value⟩ := Bool.and_eq_true_iff.mp ok
    exact certified_entropy valid many (m.route_entropy.mp (beq_iff_eq.mp route)).1
      (normal valid bound value)

structure Store where
  offsets : Std.HashMap Nat Nat := {}
  table : Nat := 0
  total : Nat := 0

def putRow (weight : Nat) (r : Row) : StateM Store Expr := do
  let mut js := #[]
  for (key,k) in r do
    let st ← get
    let i := st.offsets.getD key st.offsets.size
    if i == st.offsets.size then
      set { st with offsets := st.offsets.insert key i, table := st.table ||| (key <<< (130*i)) }
    modify fun s => {s with total := s.total + weight*k.natAbs}
    js := js.push i
  return encNats js.toList

def encFact : Fact → Expr
  | .cmi x y z => mkApp3 (mkConst ``Fact.cmi) (mkRawNatLit x) (mkRawNatLit y) (mkRawNatLit z)
  | .recs xs q js => mkApp3 (mkConst ``Fact.recs) (encNats xs) (mkRawNatLit q) (encNats js)
  | .eq x y us r => mkApp4 (mkConst ``Fact.eq) (mkRawNatLit x) (mkRawNatLit y) (encNats us) (encBool r.toNat)
  | .bal x y k js r => mkApp5 (mkConst ``Fact.bal) (mkRawNatLit x) (mkRawNatLit y) (mkRawNatLit k) (encNats js) (encBool r.toNat)

def packExpr : ProofTree → StateM Store Expr
  | .leaf w f => do
    let js ← putRow w f.row
    return mkApp3 (mkConst ``Block.leaf) (mkRawNatLit w) (encFact f) js
  | .node l r => do
    return mkApp2 (mkConst ``Block.node) (← packExpr l) (← packExpr r)

elab "packedCheck " n:num p:str : tactic => do
  let input ← IO.FS.readFile p.getString
  let .ok entry := decode n.getNat input | throwError "invalid input"
  let (js,s) := (putRow entry.denom (target (entry.metric n.getNat))).run {}
  let (w,st) := (packExpr entry.proof).run s
  let dsExpr := mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Nat) (encNats entry.ds.toList)
  let pf := mkAppN (mkConst ``packedProof) #[mkRawNatLit n.getNat, dsExpr,
    mkRawNatLit entry.sources, mkRawNatLit entry.links, mkRawNatLit entry.denom,
    mkRawNatLit st.table, mkRawNatLit (st.total.log2+1), w, js]
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let g ← getMainGoal
  g.assign (mkApp3 pf yes yes yes)
  replaceMainGoal []
end PaperTools.Net.Ray.Packed
