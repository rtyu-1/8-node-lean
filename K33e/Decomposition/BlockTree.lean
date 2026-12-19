import K33e.Decomposition.Opposite
import K33e.Weights.GeoTorso

/-!
# A two-connected block induction with marked edges

At each separator both child graphs include a virtual edge. Their intrinsic
pseudometrics are the restrictions of the original metric. The induction
invariant keeps simultaneous witnesses in the *original* graph and rules
out forbidden attachment patterns before calling the terminal case.
-/

namespace K33e
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedRing R]

theorem blockInduction (P : ∀ {U : Type}, (U → U → R) → Graph U → Graph U → Prop)
    (leaf : ∀ {U : Type} {H M : Graph U} {d : U → U → R},
      Enumerated U → Undirected H → Loopless H → Undirected M → (∀ ⦃x y⦄, M x y → H x y) →
      Protection.Metric d → Intrinsic d H → MarkedLeaf H M → P d H M)
    (glue : ∀ {U : Type} {H M : Graph U} {d : U → U → R} {a b : U} {L : U → Prop},
      Side H a b L → Undirected H → Loopless H → Undirected M → (∀ ⦃x y⦄, M x y → H x y) →
      a ≠ b → Protection.Metric d → Intrinsic d H →
      P (fun x y : Subtype L => d x.val y.val) (torso H a b L) (marks M a b L) →
      P (fun x y : Subtype (other L a b) => d x.val y.val)
        (torso H a b (other L a b)) (marks M a b (other L a b)) →
      P d H M)
    {V : Type} {G : Graph V} {d : V → V → R}
    (finite : Enumerated V) (sym : Undirected G) (simple : Loopless G)
    (free : JFree G) (bi : TwoConnected G) (m : Protection.Metric d)
    (metric : Intrinsic d G) : P d G (fun _ _ => False) := by
  have go : ∀ n : Nat, ∀ {U : Type} {H M : Graph U} {w : U → U → R}
      {f : U → V} {D : U → U → V → Prop} (xs : List U),
      xs.length = n → (∀ x, x ∈ xs) → Tracked G H M f D → Undirected H →
      Loopless H → JFree H → TwoConnected H → Protection.Metric w →
      Intrinsic w H → P w H M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U H M w f D xs size all r hs loop safe two mw geo
      rcases splitConnected two.1 with tri|⟨a,b,L,s,_⟩
      · have fin : Enumerated U := ⟨xs,all⟩
        exact leaf fin hs loop r.symm r.sub mw geo (r.leaf sym free fin hs loop tri safe)
      have ne : a ≠ b := by
        intro eq
        subst b
        obtain ⟨x,hx,xa,_⟩ := s.inside
        obtain ⟨y,hy⟩ := s.outside
        have ya : y ≠ a := fun e => hy (e.symm ▸ s.left)
        rcases (two.2 a ya xa).firstHit hy with p|⟨i,j,p,e,nj,lj⟩
        · exact p.ends.2.2 hx
        · exact nj (Or.elim (s.boundary (hs e) lj p.ends.2.2) id id)
      have child : ∀ {B : U → Prop}, Side H a b B →
          P (fun x y : Subtype B => w x.val y.val) (torso H a b B) (marks M a b B) := by
        intro B cut
        obtain ⟨ys,lt,cover⟩ := enumerate_side B cut.outside xs all
        obtain ⟨D',tracked⟩ := r.descend cut sym hs two ne
        have sub : Protection.Metric (fun x y : Subtype B => w x.val y.val) :=
          ⟨fun _ _ => mw.nonneg _ _, fun _ => mw.diag _, fun _ _ => mw.sym _ _,
           fun _ _ _ => mw.tri _ _ _⟩
        exact ih ys.length (by omega) ys rfl cover tracked (torso_sym hs) (torso_simple loop)
          (cut.jFree hs (fun _ => two) safe) (cut.twoConnected hs two ne) sub
          (cut.intrinsic hs mw geo)
      exact glue s hs loop r.symm r.sub ne mw geo (child s) (child (s.otherSide hs))
  obtain ⟨xs,all⟩ := finite
  exact go xs.length xs rfl all (Tracked.start G) sym simple free bi m metric

end K33e
