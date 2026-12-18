import GridRead
import RayRapid
open Lean Elab Tactic
namespace PaperTools.Net.Ray.Grid
theorem rapidWitness (tab : Nat) (edges demands : List (Nat × Nat)) (ds : List Nat)
    (M E d table bits : Nat) (t : Packed.Block) (js : List Nat)
    (geo : ok tab edges demands ds = true)
    (h : Packed.Rapid.test (grid tab edges demands) M E d table bits t js = true) :
    Done 8 [grid tab edges demands] :=
  done geo (Packed.normal (valid geo).2.1 (by change 8 ≤ 8; decide) (Packed.Rapid.test_sound h))

elab "rapidCheck " p:str : tactic => do
  let input ← IO.FS.readFile p.getString
  let .ok entry := decode 8 input | throwError "invalid packet"
  let m := entry.metric 8
  let (js,s) := (Packed.putRow entry.denom (target m)).run {}
  let (w,st) := (Packed.packExpr entry.proof).run s
  let pf := mkAppN (mkConst ``rapidWitness) #[mkRawNatLit (tabValue m),
    exprPairList m.edges, exprPairList m.demands, encNats entry.ds.toList,
    mkRawNatLit entry.sources, mkRawNatLit entry.links, mkRawNatLit entry.denom,
    mkRawNatLit st.table, mkRawNatLit (st.total.log2+1), w, js]
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let g ← getMainGoal
  g.assign (mkApp2 pf yes yes)
  replaceMainGoal []
end PaperTools.Net.Ray.Grid
