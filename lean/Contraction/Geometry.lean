import Entropy.Protocol

/-!
# Deleting directions and contracting blocks

Boundary and cut lists contain both orientations when an undirected graph
is represented by paired orientations. Individual directed names distinguish
parallel edges. The comparison of components preserves the edge markers
as well as the vertices.
-/

namespace PaperTools
open Diagram NCC41.Paper.Bound NCC41.Paper.Constructive

def childCut (a : Child ℝ) (p : Data ℝ) (side : Nat → Bool) : List Nat :=
  a.dirs.filter (fun d => side (a.block (p.sender d)) != side (a.block (p.receiver d)))

theorem mem_childCut {a : Child ℝ} {p : Data ℝ} {side : Nat → Bool} {d : Nat} :
    d ∈ childCut a p side ↔ d ∈ a.dirs ∧
      side (a.block (p.sender d)) ≠ side (a.block (p.receiver d)) := by
  simp [childCut]

/-- Node names in the child's block map refer to the coded names in
`Diagram.data`. The source incidence condition merely names a direction
from which to look at its component, even when this direction is deleted. -/
structure Geometry (g : Diagram) (a : Child ℝ) : Prop where
  unique : a.dirs.Nodup
  directions : ∀ e, e ∈ a.dirs ↔ e ∈ g.arcs ∧
    a.block (node (g.sender e)) ≠ a.block (node (g.receiver e))
  boundary : ∀ b e, e ∈ a.boundary b ↔ e ∈ a.dirs ∧
    (a.block (node (g.sender e)) = b ∨ a.block (node (g.receiver e)) = b)
  source : ∀ i ∈ g.ids, ∃ d, g.sender d = g.src i

namespace Geometry

variable {g : Diagram} {a : Child ℝ} {Ω : Type} [Fintype Ω]
  (h : Geometry g a) (μ : Law Ω) (v : Nat → Ω → Nat)

local notation "D" => (g.data μ v)

include h in
theorem nodup (side : Nat → Bool) : (childCut a D side).Nodup :=
  h.unique.filter _

theorem comp_transfer {d : Nat} {F G : List Nat}
    (kept : ∀ e, e ∈ G → e ∈ g.arcs)
    (avoid : ∀ e, e ∈ g.arcs → e ∉ F →
      (g.Reach F (g.sender d) (g.sender e) ∨ g.Reach F (g.sender d) (g.receiver e)) →
      e ∉ G) :
    ∀ w, g.comp d F w → g.comp d G w := by
  have move {w : Nat} (hw : g.Reach F (g.sender d) w) :
      g.Reach G (g.sender d) w := by
    induction hw with
    | root => exact .root
    | forward ha hf prev ih => exact .forward ha (avoid _ ha hf (.inl prev)) ih
    | backward ha hf prev ih => exact .backward ha (avoid _ ha hf (.inr prev)) ih
  rintro w (⟨x, rfl, r⟩ | ⟨e, rfl, hf, r⟩)
  · exact .inl ⟨x, rfl, move r⟩
  · exact .inr ⟨e, rfl, fun he => avoid e (kept e he) hf (.inl r) he, move r⟩

include h in
private theorem same_side {side : Nat → Bool} {e : Nat} (he : e ∈ g.arcs)
    (kept : e ∉ childCut a D side) :
    side (a.block (node (g.sender e))) = side (a.block (node (g.receiver e))) := by
  by_contra no
  apply kept
  apply mem_childCut.mpr
  constructor
  · exact (h.directions e).mpr ⟨he, fun eq => no (congrArg side eq)⟩
  · change side (a.block (node (g.sender e))) ≠ side (a.block (node (g.target e)))
    rw [target, if_pos he]
    exact no

include h in
private theorem side_reach {side : Nat → Bool} {x y : Nat}
    (r : g.Reach (childCut a D side) x y) :
    side (a.block (node y)) = side (a.block (node x)) := by
  induction r with
  | root => rfl
  | forward ha hf _ ih => exact (h.same_side μ v ha hf).symm.trans ih
  | backward ha hf _ ih => exact (h.same_side μ v ha hf).trans ih

include h in
theorem at_source {x y : Nat}
    (r : g.Reach (a.boundary (a.block (node x))) x y) :
    a.block (node y) = a.block (node x) := by
  induction r with
  | root => rfl
  | forward ha hf _ ih =>
    by_contra no
    exact hf ((h.boundary _ _).mpr
      ⟨(h.directions _).mpr ⟨ha, fun e => no (e.symm.trans ih)⟩, .inl ih⟩)
  | backward ha hf _ ih =>
    by_contra no
    exact hf ((h.boundary _ _).mpr
      ⟨(h.directions _).mpr ⟨ha, fun e => no (e.trans ih)⟩, .inr ih⟩)

include h in
theorem off_target {d x : Nat} (hd : d ∈ a.dirs)
    (r : g.Reach (a.boundary (a.block (node (g.receiver d)))) (g.sender d) x) :
    a.block (node x) ≠ a.block (node (g.receiver d)) := by
  induction r with
  | root => exact ((h.directions d).mp hd).2
  | forward ha hf _ ih =>
    intro eq
    exact hf ((h.boundary _ _).mpr
      ⟨(h.directions _).mpr ⟨ha, fun e => ih (e.trans eq)⟩, .inr eq⟩)
  | backward ha hf _ ih =>
    intro eq
    exact hf ((h.boundary _ _).mpr
      ⟨(h.directions _).mpr ⟨ha, fun e => ih (e.symm.trans eq)⟩, .inl eq⟩)

include h in
theorem out_of_block {d : Nat} {G : List Nat} (subset : ∀ e ∈ G, e ∈ a.dirs) :
    ∀ w, g.comp d (a.boundary (a.block (node (g.sender d)))) w → g.comp d G w := by
  apply comp_transfer (fun e he => ((h.directions e).mp (subset e he)).1)
  intro e _ hf reached he
  exact hf ((h.boundary _ _).mpr
    ⟨subset _ he, reached.imp (fun r => h.at_source r) (fun r => h.at_source r)⟩)

include h in
theorem left {side : Nat → Bool} {d : Nat} (_hd : d ∈ childCut a D side) :
    ∀ w, (g.data μ v).comp d (a.boundary (a.block ((g.data μ v).sender d))) w →
      (g.data μ v).comp d (childCut a D side) w :=
  h.out_of_block (fun _ he => (mem_childCut.mp he).1)

include h in
theorem both {d : Nat} (_hd : d ∈ a.dirs) :
    ∀ w, (g.data μ v).comp d (a.boundary (a.block ((g.data μ v).sender d))) w →
      (g.data μ v).comp d (a.boundary (a.block ((g.data μ v).receiver d))) w :=
  h.out_of_block (fun _ he => ((h.boundary _ _).mp he).1)

include h in
theorem right {side : Nat → Bool} {d : Nat} (hd : d ∈ childCut a D side) :
    ∀ w, (g.data μ v).comp d (childCut a D side) w →
      (g.data μ v).comp d (a.boundary (a.block ((g.data μ v).receiver d))) w := by
  apply comp_transfer
  · intro e he
    exact ((h.directions e).mp ((h.boundary _ _).mp he).1).1
  intro e ha hf reached he
  apply (mem_childCut.mp hd).2
  have equal := h.same_side μ v ha hf
  have prev : side (a.block (node (g.sender e))) = side (a.block (node (g.sender d))) :=
    reached.elim (h.side_reach μ v) (fun r => equal.trans (h.side_reach μ v r))
  rcases ((h.boundary _ _).mp he).2 with h₁ | h₂
  · exact prev.symm.trans (congrArg side h₁)
  · exact prev.symm.trans (equal.trans (congrArg side h₂))

include h in
theorem separated {side : Nat → Bool} {i : Nat} (hi : i ∈ (g.data μ v).ids)
    (hsep : side (a.block ((g.data μ v).src i)) ≠ side (a.block ((g.data μ v).dst i))) :
    (g.data μ v).Separated (childCut a D side) i := by
  obtain ⟨d,hd⟩ := h.source i hi
  refine ⟨d, fun iff => ?_⟩
  have input : (g.data μ v).comp d (childCut a D side) ((g.data μ v).src i) := by
    apply (g.comp_node _ _ _).mpr
    rw [hd]
    exact .root
  have r := (g.comp_node d (childCut a D side) (g.dst i)).mp (iff.mp input)
  rw [hd] at r
  exact hsep (h.side_reach μ v r).symm

end Geometry

#print axioms Geometry.left
#print axioms Geometry.right
#print axioms Geometry.both
#print axioms Geometry.separated
end PaperTools
