import Gamma.State

/-! A vertex permutation is supplied by its list of images. Only the
links and the maximal demands, in both directions, are used by a state. -/

namespace PaperTools.Net.Gamma

noncomputable def State.costGap {m : NCC41.Metric} (c : State m) : ℝ :=
  cost c.H (fun u v => (m.dist u v : ℝ)) c.p -
    cost c.H (fun u v => (m.dist u v : ℝ)) c.s

def carries (m : NCC41.Metric) (p : Array ℕ) (x y : ℕ) : Bool :=
  (pairs m).all fun (b,u,v) =>
    x.testBit (key b u v) == y.testBit (key b (p.getD u u) (p.getD v v))

def mapsLinks (m : NCC41.Metric) (p : Array ℕ) (ps : Array (ℕ × ℕ)) : Bool :=
  (oriented ps).all fun (u,v) =>
    let i := p.getD u u
    let j := p.getD v v
    (ps.contains (i,j) || ps.contains (j,i)) && m.dist i j == m.dist u v

def autoOK (m : NCC41.Metric) (p : Array ℕ) : Bool :=
  ((List.range m.n).all fun u =>
    Nat.ble (p.getD u u + 1) m.n &&
      (List.range m.n).all fun v =>
        u == v || p.getD u u != p.getD v v) &&
    mapsLinks m p m.demands && mapsLinks m p m.edges

end PaperTools.Net.Gamma
