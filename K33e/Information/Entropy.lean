import K33e.Information.Layers

/-! The signed regional potential. Rows are (q,H), so the positive
coefficient is attached to the complement of H. Equal rows can coexist. -/
noncomputable section
namespace K33e.Entropy

open Lean.Grind Std Protocol Layers
variable {V R : Type} [CommRing R]

abbrev Row (V R : Type) := R × Region V

def region (a : Row V R) : Region V := fun z => ¬ a.2 z
def weight (s : V) (a : Row V R) := a.1 * bit R (region a s)
def debit (tax : V → R) (s z : V) := tax z * bit R (z ≠ s)
def hit (a : Row V R) (T : Region V) := ∃ z, T z ∧ a.2 z

def budget (nodes : List V) (rows : List (Row V R)) (tax : V → R) (s : V) (T : Region V) :=
  total rows (fun a => weight s a * bit R (hit a T)) -
  total nodes (fun z => debit tax s z * bit R (T z))

def potential (nodes : List V) (rows : List (Row V R)) (tax : V → R) (f : State V R) :=
  total rows (fun a => a.1 * f (region a)) - total nodes (fun z => tax z * f (except z))

variable {nodes : List V} {rows : List (Row V R)} {tax : V → R}
    {edge : V → V → Prop} {d : V → V → R}

theorem delta (f g : State V R) (p : Row V R → R) (q : V → R)
    (hp : ∀ a, a.1 * (f (region a) - g (region a)) = p a)
    (hq : ∀ z, tax z * (f (except z) - g (except z)) = q z) :
    potential nodes rows tax f - potential nodes rows tax g =
      total rows p - total nodes q := by
  have e : total rows p = total rows (fun a => a.1 * f (region a)) -
      total rows (fun a => a.1 * g (region a)) := by
    rw [← Layers.sub]
    apply Layers.eq
    intro a _
    rw [← hp]
    grind only
  have l : total nodes q = total nodes (fun z => tax z * f (except z)) -
      total nodes (fun z => tax z * g (except z)) := by
    rw [← Layers.sub]
    apply Layers.eq
    intro z _
    rw [← hq]
    grind only
  unfold potential
  rw [e,l]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

structure Certificate (nodes : List V) (rows : List (Row V R)) (tax : V → R)
    (edge : V → V → Prop) (d : V → V → R) : Prop where
  weights : ∀ a ∈ rows, 0 ≤ a.1
  nonneg : ∀ s t, 0 ≤ d s t
  covers : ∀ s t (T : Region V), T t → d s t ≤ budget nodes rows tax s T
  base : ∀ s T, 0 ≤ budget nodes rows tax s T
  tight : ∀ u v, edge u v → budget nodes rows tax u (fun z => z = v) = d u v

variable (c : Certificate nodes rows tax edge d)
include c

theorem threshold (s t : V) (J : Region V → R) (i : V → R)
    (large : ∀ C : Region V, ∀ z, ¬ C z → i z ≤ J C) (h : R) :
    total nodes (fun z => debit tax s z * step (i z) h) + d s t * step (i t) h ≤
      total rows (fun a => weight s a * step (J (region a)) h) := by
  let T : Region V := fun z => h ≤ i z
  have e : d s t * step (i t) h ≤ budget nodes rows tax s T := by
    unfold step bit
    split
    · have := c.covers s t T ‹h ≤ i t›
      grind only
    · have := c.base s T
      grind only
  have up : total rows (fun a => weight s a * bit R (hit a T)) ≤
      total rows (fun a => weight s a * step (J (region a)) h) := by
    apply Layers.mono
    intro a ha
    have w := c.weights a ha
    have pos : 0 ≤ weight s a := by
      unfold weight bit
      split <;> grind only
    apply OrderedRing.mul_le_mul_of_nonneg_left _ pos
    have imp : hit a T → h ≤ J (region a) := by
      rintro ⟨z,hz,hn⟩
      exact Std.le_trans hz (large _ z (fun n => n hn))
    unfold step bit
    split <;> split <;> grind
  unfold budget at e
  unfold step at e up ⊢
  unfold T at e up
  grind only

theorem disclosureBound : DisclosureBound d (potential nodes rows tax) where
  nonneg := c.nonneg
  strip := by
    intro s t J i f g jpos ipos large change localChange
    obtain ⟨b,I,gI,e⟩ := exact_steps (i t :: (nodes.map i ++ rows.map (fun a => J (region a))))
    have up := gI.compare _ _ fun h _ _ => threshold c s t J i large h
    have ex : ∀ z ∈ nodes, I (step (i z)) = i z :=
      fun z hz => e _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hz))) (ipos z)
    have ey : ∀ a ∈ rows, I (step (J (region a))) = J (region a) :=
      fun a ha => e _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ha))) (jpos _)
    rw [gI.plus, gI.times (d s t) (step (i t)), e _ List.mem_cons_self (ipos _),
      gI.weighted nodes (debit tax s) i ex,
      gI.weighted rows (weight s) (fun a => J (region a)) ey] at up
    have dif : potential nodes rows tax f - potential nodes rows tax g =
        total rows (fun a => weight s a * J (region a)) -
        total nodes (fun z => debit tax s z * i z) := by
      apply delta
      · intro a
        rw [change]
        unfold weight
        grind only
      · intro z
        rw [localChange]
        unfold debit
        grind only
    rw [dif]
    grind only

end K33e.Entropy
