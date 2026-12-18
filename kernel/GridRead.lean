import PackedRead
import RayGrid
open Lean Elab Tactic
namespace PaperTools.Net.Ray.Grid
theorem applyWitness (tab : Nat) (edges demands : List (Nat × Nat)) (ds : List Nat)
    (M E d table bits : Nat) (t : Packed.Block) (js : List Nat)
    (geo : ok tab edges demands ds = true)
    (h : Packed.verify (grid tab edges demands) M E d table bits t js = true) :
    Done 8 [grid tab edges demands] :=
  done geo (Packed.normal (valid geo).2.1 (by change 8 ≤ 8; decide) h)

def exprPairList (pairs : Array (Nat × Nat)) : Expr :=
  let nat := mkConst ``Nat
  let ty := mkApp2 (mkConst ``Prod [.zero,.zero]) nat nat
  pairs.foldr (fun (x,y) t => mkApp3 (mkConst ``List.cons [.zero]) ty
    (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat nat (mkRawNatLit x) (mkRawNatLit y)) t)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def tabValue (m : NCC41.Metric) : Nat := Id.run do
  let mut tab := 0
  for i in [:8] do
    for j in [:8] do
      tab := tab ||| (m.dist i j <<< (64*i+8*j))
  return tab

elab "gridCheck " p:str : tactic => do
  let input ← IO.FS.readFile p.getString
  let .ok entry := decode 8 input | throwError "invalid packet"
  let m := entry.metric 8
  let (js,s) := (Packed.putRow entry.denom (target m)).run {}
  let (w,st) := (Packed.packExpr entry.proof).run s
  let pf := mkAppN (mkConst ``applyWitness) #[mkRawNatLit (tabValue m),
    exprPairList m.edges, exprPairList m.demands, encNats entry.ds.toList,
    mkRawNatLit entry.sources, mkRawNatLit entry.links, mkRawNatLit entry.denom,
    mkRawNatLit st.table, mkRawNatLit (st.total.log2+1), w, js]
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let g ← getMainGoal
  g.assign (mkApp2 pf yes yes)
  replaceMainGoal []
end PaperTools.Net.Ray.Grid
