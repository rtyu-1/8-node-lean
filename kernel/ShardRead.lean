import RayShards
import GridRead

open Lean Elab Tactic
namespace PaperTools.Net.Ray.Grid
open Packed

theorem applyParts (tab : Nat) (edges demands : List (Nat × Nat)) (ds : List Nat)
    (M E d table bits : Nat) (a : Digest) (js : List Nat)
    (geo : ok tab edges demands ds = true)
    (parts : Part (grid tab edges demands) M E table bits a)
    (h : closeCheck (grid tab edges demands) M E d table bits a js = true) :
    Done 8 [grid tab edges demands] :=
  done geo (finish (valid geo).2.1 (by change 8 ≤ 8; decide) parts h)

def formDigest (s : Packed.Store) (bits : Nat) (ts : Array ProofTree) : Digest := Id.run do
  let mut d := Packed.zero
  for leaf in ts do
    if let .leaf k f := leaf then
      for (key,c) in f.row do
        let idx := s.offsets.getD key s.offsets.size
        let u := k*c.natAbs
        let part := slot bits idx u
        if 0 ≤ c then
          d := { d with pos := d.pos + part, total := d.total + u }
        else
          d := { d with neg := d.neg + part, total := d.total + u }
  return d

def digestExpr (d : Digest) : Expr :=
  mkApp4 (mkConst ``Digest.mk) (mkConst ``Bool.true)
    (mkRawNatLit d.pos) (mkRawNatLit d.neg) (mkRawNatLit d.total)

def makePart (args : Array Expr) (s : Packed.Store) (bits : Nat) (ts : Array ProofTree) :
    TacticM (Expr × Expr) := do
  let value := digestExpr (formDigest s bits ts)
  let (term,_) := (packExpr (asTree ts)).run s
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Digest) value
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let ty := mkAppN (mkConst ``Packed.Part) (args.push value)
  let pf := mkAppN (mkConst ``leafPart) (args ++ #[value,term,refl,yes])
  let nm ← withOptions (Elab.async.set · false) (Meta.mkAuxLemma [] ty pf (cache := false))
  return (value,mkConst nm)

elab "shardCheck " p:str batch:num : tactic => do
  let input ← IO.FS.readFile p.getString
  let .ok entry := decode 8 input | throwError "invalid packet"
  let m := entry.metric 8
  let (js,s) := (putRow entry.denom (target m)).run {}
  let (_,st) := (packExpr entry.proof).run s
  let chunksize := batch.getNat
  unless chunksize > 0 do throwError "empty batch"
  let b := st.total.log2+1
  let tab := mkRawNatLit (tabValue m)
  let edges := exprPairList m.edges
  let demands := exprPairList m.demands
  let src := mkRawNatLit entry.sources
  let net := mkRawNatLit entry.links
  let table := mkRawNatLit st.table
  let bits := mkRawNatLit b
  let g := mkApp3 (mkConst ``grid) tab edges demands
  let args := #[g,src,net,table,bits]
  let mut level : Array (Expr × Expr) := #[]
  let mut pending : Array ProofTree := #[]
  for line in (input.trim.splitOn "\n").tail do
    let .ok leaf := decodeFact 8 line | throwError "bad row"
    pending := pending.push leaf
    if pending.size == chunksize then
      level := level.push (← makePart args st b pending)
      pending := #[]
  if !pending.isEmpty then
    level := level.push (← makePart args st b pending)
  for _ in [:level.size] do
    if level.size < 2 then break
    let mut next := #[]
    for i in [:level.size/2] do
      let (u,hu) := level[2*i]!
      let (v,hv) := level[2*i+1]!
      let sum := mkApp2 (mkConst ``plus) u v
      let proof := mkAppN (mkConst ``joinPart) (args ++ #[u,v,hu,hv])
      next := next.push (sum,proof)
    if level.size % 2 == 1 then next := next.push level.back!
    level := next
  let (total,parts) := level[0]!
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := mkAppN (mkConst ``applyParts) #[tab,edges,demands,encNats entry.ds.toList,src,net,
    mkRawNatLit entry.denom,table,bits,total,js,yes,parts,yes]
  let goal ← getMainGoal
  goal.assign pf
  replaceMainGoal []
end PaperTools.Net.Ray.Grid
