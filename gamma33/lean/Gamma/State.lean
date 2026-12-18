import Metrics.PacketIO
import Foundations.Metric

/-! At 16 vertices the oriented pairs require two 256-bit layers.
The first selects source packets, the second selects transmissions.
The tags, offsets and stride in this directory are local to Γ₃,₃, so
the existing eight-site checker and its tables remain unchanged. -/
noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery NCC41.Metric
structure State (m : NCC41.Metric) where
  H : Rank
  s : Tape
  p : Tape
  run : Code H s p
  fresh : Fresh H s p
  hs : On (Link m.demands) s
  hp : On (Link m.edges) p
  valid : m.Valid

variable {m : NCC41.Metric}

def key (b u v : ℕ) := b + 16*u + v
def sel (b q : ℕ) (a : Packet) : Prop := q.testBit (key b a.src a.dst) = true

def State.obs (c : State m) (q : ℕ) :=
  join (see (sel 0 q) c.s) (see (sel 256 q) c.p)

def State.h (c : State m) (q : ℕ) := c.H (c.obs q)

def State.units (c : State m) (q : ℕ) :=
  total c.H (sel 0 q) c.s + total c.H (sel 256 q) c.p

def oriented (ps : Array (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ps.toList.flatMap fun e => [e,e.swap]

def pairs (m : NCC41.Metric) :=
  ((oriented m.demands).map fun e => (0,e.1,e.2)) ++
  ((oriented m.edges).map fun e => (256,e.1,e.2))

def sub (x y : ℕ) := (x &&& y) == x
end PaperTools.Net.Gamma
