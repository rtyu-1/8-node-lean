import Entropy.Protocol
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Classical
namespace PaperTools.Net
open NCC41.ZeroRecovery
structure Packet where
  src : ℕ
  dst : ℕ
  msg : Mask

abbrev Tape := List Packet
abbrev Rank := Mask → ℝ

def see (P : Packet → Prop) : Tape → Mask
  | [] => []
  | a :: l => join (if P a then a.msg else []) (see P l)

def total (H : Rank) (P : Packet → Prop) (l : Tape) : ℝ :=
  (l.map fun a => if P a then H a.msg else 0).sum

def cost (H : Rank) (d : ℕ → ℕ → ℝ) (l : Tape) : ℝ :=
  (l.map fun a => d a.src a.dst * H a.msg).sum

def Knows (H : Rank) (x y : Mask) := H (join x y) = H x

def touches (u : ℕ) (a : Packet) := a.src = u ∨ a.dst = u

def view (s p : Tape) (u : ℕ) :=
  join (see (fun a => a.src = u) s) (see (touches u) p)

def Independent (H : Rank) (s : Tape) : Prop :=
  ∀ P : Packet → Prop, H (see P s) = total H P s

def Causal (H : Rank) (s p : Tape) : Prop :=
  ∀ l a r, p = l ++ a :: r → Knows H (view s l a.src) a.msg

structure Code (H : Rank) (s p : Tape) : Prop where
  laws : Laws H
  ind : Independent H s
  send : Causal H s p
  read : ∀ a ∈ s, Knows H (view s p a.dst) a.msg

def Fresh (H : Rank) (s p : Tape) : Prop :=
  ∀ l a r, p = l ++ a :: r →
    NCC41.ZeroRecovery.cond H a.msg (view s l a.dst) = H a.msg

def On (R : ℕ → ℕ → Prop) (l : Tape) : Prop := ∀ a ∈ l, R a.src a.dst

end PaperTools.Net
