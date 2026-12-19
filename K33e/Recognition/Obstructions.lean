import K33e.Monotonicity.Gain
import Mathlib.Order.WellQuasiOrder

/-!
# A finite basis of minor-minimal graphs admitting coding advantage

We take the graph minor theorem in its sequence form. Distinct encodings
of the same graph need not be equal. Choosing one representative for
mutual minor containment makes the minimal representatives an antichain.
-/

namespace K33e.Recognition

/-- A finite simple undirected graph with numbered vertices and edges.
The ordering of edges and the choice of orientation are arbitrary. -/
structure Network where
  n : ℕ
  m : ℕ
  ends : Fin m → Fin n × Fin n
  loopless : ∀ e, (ends e).1 ≠ (ends e).2
  simple : ∀ e f, LP.Hop ends e (ends f).1 (ends f).2 → e = f

def Network.adj (G : Network) : Graph (Fin G.n) :=
  fun x y => ∃ e, LP.Hop G.ends e x y

def Network.gain (G : Network) : Prop := AdmitsGain G.ends

def below (H G : Network) : Prop := Minor H.adj G.adj

theorem self_minor (G : Network) : below G G := by
  refine ⟨fun i x => i = x, fun i => ⟨i, rfl⟩, fun {_ _ _} h k => h.trans k.symm, ?_, ?_⟩
  · intro i x y hx hy
    subst x
    subst y
    exact .stay rfl
  · intro i j h
    exact ⟨i, j, rfl, rfl, h⟩

instance : IsPreorder Network below where
  refl := self_minor
  trans _ _ _ a b := Minor.trans a b

theorem gain_up {H G : Network} (h : below H G) : H.gain → G.gain :=
  minor_monotonicity H.ends G.ends h

/-- Minimality modulo mutual minor containment. -/
def MinimalGain (H : Network) : Prop :=
  H.gain ∧ ∀ G, below G H → G.gain → below H G

structure Basis (patterns : List Network) : Prop where
  unique : patterns.Nodup
  minimal : ∀ H ∈ patterns, MinimalGain H
  incomparable : ∀ H ∈ patterns, ∀ K ∈ patterns, below H K → H = K
  detects : ∀ G, G.gain ↔ ∃ H ∈ patterns, below H G

private def same : Setoid Network where
  r H G := below H G ∧ below G H
  iseqv := ⟨fun G => ⟨self_minor G, self_minor G⟩, fun h => h.symm,
    fun h k => ⟨Minor.trans h.1 k.1, Minor.trans k.2 h.2⟩⟩

private noncomputable def rep (G : Network) : Network := (Quotient.mk same G).out

private theorem rep_rel (G : Network) : below (rep G) G ∧ below G (rep G) :=
  @Quotient.exact _ same _ _ (Quotient.out_eq (Quotient.mk same G))

private theorem rep_eq {G H : Network} (gh : below G H) (hg : below H G) : rep G = rep H :=
  congrArg Quotient.out (@Quotient.sound _ same G H ⟨gh, hg⟩)

/-- The only input here beyond the proved network results is the
well-quasi-ordering of finite simple graphs by the minor relation. -/
theorem finite_basis_of (wqo : WellQuasiOrdered below) : ∃ F, Basis F := by
  classical
  let S : Set Network := {H | MinimalGain H ∧ rep H = H}
  have anti : IsAntichain below S := by
    intro H h K k ne hk
    exact ne (h.2.symm.trans ((rep_eq hk (k.1.2 H hk h.1.1)).trans k.2))
  have fin := anti.finite_of_wellQuasiOrdered wqo
  let F := fin.toFinset.toList
  have mem (H) : H ∈ F ↔ H ∈ S := by simp [F]
  refine ⟨F, Finset.nodup_toList _, fun H h => ((mem H).mp h).1,
    fun H h K k => anti.eq ((mem H).mp h) ((mem K).mp k), ?_⟩
  intro G
  constructor
  · intro good
    let C : Set Network := {H | below H G ∧ H.gain}
    have ne : C.Nonempty := ⟨G, self_minor G, good⟩
    let wf := wqo.wellFounded
    let H := wf.min C ne
    have h : below H G ∧ H.gain := wf.min_mem C ne
    obtain ⟨a, b⟩ := rep_rel H
    refine ⟨rep H, (mem _).mpr ⟨⟨gain_up b h.2, ?_⟩, rep_eq a b⟩, Minor.trans a h.1⟩
    intro K kh kg
    have step : below K H := Minor.trans kh a
    have incl : K ∈ C := ⟨Minor.trans step h.1, kg⟩
    have rev : below H K := by
      by_contra no
      exact wf.not_lt_min C ne incl ⟨step, no⟩
    exact Minor.trans a rev
  · rintro ⟨H, h, sub⟩
    exact gain_up sub ((mem H).mp h).1.1

end K33e.Recognition
