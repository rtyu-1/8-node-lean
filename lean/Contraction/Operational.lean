import Simulation.Books
import Contraction.Child
import Contraction.Geometry

/-!
# Finite codes on a contracted network

A successful row describes a tuple of input messages on which every
required decoder works. On these rows each wire index and its local
copies obey ordinary causal encoding and decoding. Internal traffic is
omitted. A message with a singleton alphabet is public and constant.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {A : Type}

def valid (g : Diagram) (D : ℕ → Finset A) (w : ℕ → A) : Prop :=
  ∀ i ∈ g.ids, w i ∈ D i

def viewEq (g : Diagram) (a : Child ℝ) (mem : ℕ → (ℕ → A) → A)
    (t b : ℕ) (w w' : ℕ → A) : Prop :=
  (∀ i ∈ g.ids, a.block (node (g.src i)) = b → w i = w' i) ∧
  ∀ j < t, g.dir j ∈ a.boundary b → mem j w = mem j w'

def permittedLoad (g : Diagram) (a : Child ℝ) (rates : ℕ → ℝ) (n : ℕ) (d : ℝ)
    (wires : ℕ → ℕ) : Prop :=
  ∀ t < g.length, g.dir t ∈ a.dirs →
    0 < wires t ∧ Real.log (wires t) / Real.log 2 ≤ (n:ℝ) * (rates t + d)

structure Trace (g : Diagram) (a : Child ℝ) (D : ℕ → Finset A)
    (S : (ℕ → A) → Prop) (wires : ℕ → ℕ) (tag : ℕ → (ℕ → A) → ℕ)
    (mem : ℕ → (ℕ → A) → A) : Prop where
  fits : ∀ t < g.length, g.dir t ∈ a.dirs → ∀ w, S w → valid g D w → tag t w < wires t
  send : ∀ t < g.length, g.dir t ∈ a.dirs → ∀ w w', S w → S w' → valid g D w → valid g D w' →
    viewEq g a mem t (a.block (node (g.sender (g.dir t)))) w w' →
    tag t w = tag t w' ∧ mem t w = mem t w'
  recv : ∀ t < g.length, g.dir t ∈ a.dirs → ∀ w w', S w → S w' → valid g D w → valid g D w' →
    viewEq g a mem t (a.block (node (g.receiver (g.dir t)))) w w' →
    tag t w = tag t w' → mem t w = mem t w'
  decode : ∀ i ∈ g.ids, ∀ w w', S w → S w' → valid g D w → valid g D w' →
    viewEq g a mem g.length (a.block (node (g.dst i))) w w' → w i = w' i

def error (S : (ℕ → A) → Prop) (w : ℕ → A) : ℝ := if S w then 0 else 1

def Block (g : Diagram) (a : Child ℝ) (r rates : ℕ → ℝ) (n : ℕ) (d e : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (D : ℕ → Finset A) (h : ∀ i, (D i).Nonempty)
    (v₀ : ℕ → A) (S : (ℕ → A) → Prop) (wires : ℕ → ℕ) (tag : ℕ → (ℕ → A) → ℕ)
    (mem : ℕ → (ℕ → A) → A),
    (∀ i ∈ g.ids, (n:ℝ) * (r i - d) ≤ Real.log (D i).card / Real.log 2) ∧
    permittedLoad g a rates n d wires ∧ Trace g a D S wires tag mem ∧
    average (fun i => uniform (D i) (h i)) (error S) g.ids v₀ ≤ e

def totalRate (g : Diagram) (rates : ℕ → ℝ) (d : ℕ) : ℝ :=
  ((Data.directions g.dir d g.events).map rates).sum

/-- Independent, uniform messages and vanishing average block error.
No information quantities from a parent execution occur here. -/
def VanishingLower (base : Diagram) (a : Child ℝ) : Prop :=
  ∀ g, Pairing.SameGraph base g → ∀ r rates : ℕ → ℝ,
    (∀ i ∈ g.ids, 0 ≤ r i) →
    (∀ t < g.length, g.dir t ∈ a.dirs → 0 ≤ rates t) →
    (∀ d e : ℝ, 0 < d → 0 < e → ∀ᶠ n : ℕ in Filter.atTop, Block g a r rates n d e) →
    bill g.ids a.coeff r ≤ bill a.dirs a.price (totalRate g rates)

end PaperTools.Feedback
