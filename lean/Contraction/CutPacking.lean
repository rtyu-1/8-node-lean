import Contraction.Geometry
import Contraction.Pairings

/-!
# A direct contraction theorem for fractionally packed cuts

For a crossing direction, the sender component after deleting a cut is
sandwiched between the components for the two block boundaries. Thus
the charge lost in one separation is bounded by the sum of directional
increments on the cut. Summing over any fractional cut packing proves
the child inequality without a channel simulation or a child code oracle.
-/

noncomputable section
namespace PaperTools
open Diagram NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

def crosses (s : Bits) (x y : Nat) : ℝ := if s x ≠ s y then 1 else 0

def cutWeight : List (ℝ × Bits) → Nat → Nat → ℝ
  | [], _, _ => 0
  | (w,s) :: cs, x, y => w * crosses s x y + cutWeight cs x y

/-- Geometric certificate, independent of the choice of code. -/
def CutPacking (g : Diagram) (a : Child ℝ) : Prop :=
  ∃ cs : List (ℝ × Bits), (∀ c ∈ cs, 0 ≤ c.1) ∧
    (∀ i ∈ g.ids, a.coeff i ≤
      cutWeight cs (a.block (node (g.src i))) (a.block (node (g.dst i)))) ∧
    (∀ d ∈ a.dirs, cutWeight cs (a.block (node (g.sender d)))
      (a.block (node (g.receiver d))) ≤ a.price d)

namespace CutPacking

def increment (p : Data ℝ) (a : Child ℝ) (K L : Bits) (d : Nat) : ℝ :=
  p.q d (a.boundary (a.block (p.receiver d))) K -
  p.q d (a.boundary (a.block (p.sender d))) L

def clients (p : Data ℝ) (a : Child ℝ) (dist : Nat → Nat → ℝ) (i : Nat) : ℝ :=
  dist (a.block (p.src i)) (a.block (p.dst i))

def links (p : Data ℝ) (a : Child ℝ) (dist : Nat → Nat → ℝ) (d : Nat) : ℝ :=
  dist (a.block (p.sender d)) (a.block (p.receiver d))

private theorem compare_q {p : Data ℝ} (run : p.Schedule) {d : Nat}
    {F G : List Nat} {K L : Bits}
    (smaller : ∀ w, p.comp d F w → p.comp d G w)
    (order : ∀ i ∈ p.ids, L i = true → K i = true) :
    p.q d F K ≤ p.q d G L :=
  Pairing.compatible_value run
    (x := ⟨d,G,L,0⟩) (y := ⟨d,F,K,0⟩) ⟨rfl,smaller,fun i hi _ => order i hi⟩

private theorem through_cut {p : Data ℝ} {a : Child ℝ} {K L T : Bits}
    {side : Bits} (F : List Nat)
    (Fdef : F = childCut a p side)
    (step : ∀ d ∈ F, p.q d F K - p.q d F T ≤ increment p a K L d) :
    joint F K p.q - joint F T p.q ≤
      bill a.dirs (links p a (crosses side)) (increment p a K L) := by
  let hit := fun d => side (a.block (p.sender d)) != side (a.block (p.receiver d))
  suffices aux : ∀ ds : List Nat, ds ⊆ a.dirs →
      ((ds.filter hit).map (fun d => p.q d F K)).sum -
      ((ds.filter hit).map (fun d => p.q d F T)).sum ≤
      bill ds (links p a (crosses side)) (increment p a K L) by
    have e : a.dirs.filter hit = F := Fdef.symm
    have hv := aux a.dirs (fun _ he => he)
    rw [e] at hv
    exact hv
  intro ds
  induction ds with
  | nil => intros; simp [bill]
  | cons d ds ih =>
    intro sub
    have tail := ih (fun e he => sub (List.mem_cons_of_mem d he))
    rw [List.filter_cons]
    change _ ≤ links p a (crosses side) d * increment p a K L d +
      bill ds (links p a (crosses side)) (increment p a K L)
    split
    · rename_i h
      have diff : side (a.block (p.sender d)) ≠ side (a.block (p.receiver d)) := by
        simpa [hit] using h
      have mem : d ∈ F := by
        rw [Fdef]
        exact mem_childCut.mpr ⟨sub List.mem_cons_self,diff⟩
      have unit : links p a (crosses side) d = 1 := if_pos diff
      rw [unit,one_mul]
      simp only [List.map_cons,List.sum_cons]
      linarith only [tail, step d mem]
    · rename_i h
      have same : ¬ (side (a.block (p.sender d)) ≠ side (a.block (p.receiver d))) := by
        simpa [hit] using h
      have zero : links p a (crosses side) d = 0 := if_neg same
      rw [zero,zero_mul,zero_add]
      exact tail

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : Nat → Ω → Nat}
  {a : Child ℝ} {K L : Bits}

local notation "D" => (g.data μ v)

theorem single (h : Executes g μ v) (geo : Geometry g a)
    (order : ∀ i ∈ g.ids, K i = true → L i = true) (s : Bits) :
    bill g.ids (clients D a (crosses s)) (selected K L (D).r) ≤
      bill a.dirs (links D a (crosses s)) (increment D a K L) := by
  let F := childCut a D s
  let T : Bits := fun i =>
    if s (a.block ((D).src i)) ≠ s (a.block ((D).dst i)) then L i else K i
  have changed : ∀ i ∈ (D).ids, K i ≠ T i → (D).Separated F i := by
    intro i hi ne
    apply geo.separated μ v hi
    by_contra eq
    exact ne (by simp [T,eq])
  have comp : ∀ i ∈ (D).ids, T i = true → L i = true := by
    intro i hi hi'
    unfold T at hi'
    split at hi'
    · exact hi'
    · exact order i hi hi'
  have eq : bill g.ids (clients D a (crosses s)) (selected K L (D).r) =
      bill (D).ids (changeBy K T) (D).r := by
    unfold bill
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold selected clients crosses T changeBy flag
    by_cases cx : s (a.block ((D).src i)) = s (a.block ((D).dst i)) <;> simp [cx]
  rw [eq, eq_sub_of_add_eq ((D).separation h.entropy F K T (geo.nodup μ v s) changed)]
  apply through_cut F (side := s) rfl
  intro d hd
  exact sub_le_sub
    (compare_q h.schedule (geo.right μ v hd) (fun _ _ hh => hh))
    (compare_q h.schedule (geo.left μ v hd) comp)

theorem sum (h : Executes g μ v) (geo : Geometry g a)
    (order : ∀ i ∈ g.ids, K i = true → L i = true)
    (cs : List (ℝ × Bits)) (nonneg : ∀ c ∈ cs, 0 ≤ c.1) :
    bill g.ids (clients D a (cutWeight cs)) (selected K L (D).r) ≤
      bill a.dirs (links D a (cutWeight cs)) (increment D a K L) := by
  induction cs with
  | nil =>
    change bill _ (fun _ => 0) _ ≤ bill _ (fun _ => 0) _
    rw [bill0,bill0]
  | cons c cs ih =>
    obtain ⟨w,s⟩ := c
    have pos : 0 ≤ w := nonneg _ List.mem_cons_self
    have tail := ih (fun d hd => nonneg d (List.mem_cons_of_mem _ hd))
    change bill g.ids (fun i => w * clients D a (crosses s) i + clients D a (cutWeight cs) i)
      (selected K L (D).r) ≤
      bill a.dirs (fun d => w * links D a (crosses s) d + links D a (cutWeight cs) d)
      (increment D a K L)
    rw [billSum,billSum,billScale,billScale]
    exact add_le_add (mul_le_mul_of_nonneg_left (single h geo order s) pos) tail

theorem nonnegative (h : Executes g μ v) (geo : Geometry g a)
    (order : ∀ i ∈ g.ids, K i = true → L i = true)
    (d : Nat) (hd : d ∈ a.dirs) : 0 ≤ increment D a K L d :=
  sub_nonneg.mpr (compare_q h.schedule (geo.both μ v hd) order)

private theorem mono (I : List Nat) (f g r : Nat → ℝ)
    (step : ∀ i ∈ I, f i ≤ g i) (pos : ∀ i ∈ I, 0 ≤ r i) :
    bill I f r ≤ bill I g r := by
  induction I with
  | nil => exact le_rfl
  | cons i I ih =>
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (step i List.mem_cons_self) (pos i List.mem_cons_self)
    · exact ih (fun _ hi => step _ (List.mem_cons_of_mem i hi))
        (fun _ hi => pos _ (List.mem_cons_of_mem i hi))

theorem covered (h : Executes g μ v) (geo : Geometry g a)
    (packing : CutPacking g a)
    (order : ∀ i ∈ g.ids, K i = true → L i = true) :
    bill (D).ids (fun i => a.coeff i * changeBy K L i) (D).r ≤
      charge a (D).sender (D).receiver K L (D).q := by
  obtain ⟨cs,nn,cov,cap⟩ := packing
  rw [selectedBill]
  have selected_nonneg : ∀ i ∈ (D).ids, 0 ≤ selected K L (D).r i := by
    intro i hi
    apply mul_nonneg
    · unfold changeBy flag bitVal
      have ht := order i hi
      cases hk : K i <;> cases hl : L i <;> simp [hk,hl] at ht ⊢
    · change 0 ≤ ent μ v (g.value i)
      have hm := (ent_laws μ v).mono [] (g.value i)
      rw [(ent_laws μ v).zero] at hm
      exact hm
  refine le_trans (mono _ _ (clients D a (cutWeight cs)) _ cov selected_nonneg)
    (le_trans (sum h geo order cs nn) ?_)
  change bill a.dirs _ _ ≤ bill a.dirs a.price (increment D a K L)
  apply mono _ _ _ _ _ (nonnegative h geo order)
  intro d hd
  have td : g.target d = g.receiver d := if_pos ((geo.directions d).mp hd).1
  change cutWeight cs _ (a.block (node (g.target d))) ≤ _
  rw [td]
  exact cap d hd

end CutPacking

/-- The local contraction estimate from a fractional cut packing. -/
theorem cutPacking_bound {Ω : Type} [Fintype Ω] {g : Diagram}
    {μ : Law Ω} {v : Nat → Ω → Nat} {a : Child ℝ}
    (h : Executes g μ v) (geo : Geometry g a)
    (packing : CutPacking g a) (w : ℝ) (K L : Bits)
    (ok : Pairing.Permitted (g.data μ v) (.contract w a K L)) :
    Pairing.LocalBound (g.data μ v) (.contract w a K L) :=
  CutPacking.covered h geo packing ok.2.2.2.1

#print axioms cutPacking_bound
end PaperTools
