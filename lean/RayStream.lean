import RayCatalog

/-! Decimal witness transport. The driver prints the complete distance
vector next to each accepted entry for comparison against the catalogue. -/
namespace PaperTools.Net.Ray

instance : Inhabited ProofTree := ⟨.leaf 0 (.cmi 0 0 0)⟩

def asTree (xs : Array ProofTree) : ProofTree := Id.run do
  let mut level := xs
  for _ in [:xs.size] do
    if level.size ≤ 1 then break
    let mut next : Array ProofTree := #[]
    for i in [:level.size/2] do
      next := next.push (.node level[2*i]! level[2*i+1]!)
    if level.size % 2 == 1 then next := next.push level.back!
    level := next
  return level[0]!

private def nums (s : String) : Except String (List ℕ) :=
  (s.splitOn " ").mapM fun x =>
    match x.toNat? with
    | some n => pure n
    | none => throw "expected a decimal integer"

def decodeFact (n : ℕ) (s : String) : Except String ProofTree := do
  match ← nums s with
  | [0,w,x,y,z] => return .leaf w (.cmi x y z)
  | 1::w::q::ys => return .leaf w (.recs (ys.take n) q (ys.drop n))
  | 2::w::r::x::y::path => return .leaf w (.eq x y path (r == 1))
  | 3::w::r::x::y::k::js => return .leaf w (.bal x y k js (r == 1))
  | _ => throw "bad fact"

def decode (n : ℕ) (s : String) : Except String Entry := do
  let head::rest := s.trim.splitOn "\n" | throw "no header"
  let d::M::E::ds ← nums head | throw "no distances"
  let mut leaves := #[]
  for row in rest do
    leaves := leaves.push (← decodeFact n row)
  if leaves.isEmpty then throw "no leaves"
  return ⟨ds.toArray,M,E,d,asTree leaves⟩

def replay (path : System.FilePath) (n i : ℕ) : IO Unit := do
  let name := s!"{n}_{i}"
  let raw ← IO.FS.readFile (path / name)
  let .ok e := decode n raw | throw (IO.userError s!"bad data {name}")
  if !e.check n then throw (IO.userError s!"rejected {name}")
  IO.println s!"OK {name} {(e.metric n).route} {e.ds.toList}"

def run (args : List String) : IO Unit := do
  let [root,ns,lo,hi] := args | throw (IO.userError "expected directory, order, first, last")
  for i in [lo.toNat! : hi.toNat! + 1] do
    replay root ns.toNat! i
end PaperTools.Net.Ray

def main (args : List String) : IO Unit := PaperTools.Net.Ray.run args
