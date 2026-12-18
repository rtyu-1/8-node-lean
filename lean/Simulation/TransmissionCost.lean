import Simulation.CapacityLimit

/-!
# Per-transmission alphabet accounting

There is a finite alphabet at each send. The alphabet for a physical
edge is the product over transmissions in both directions. Its logarithmic
cost is exactly the sum charged to that edge.
-/
noncomputable section
namespace PaperTools.Pairing

open NCC41.Paper.Bound

def sendCost (A : ℕ → Type) [size : ∀ t, Fintype (A t)] (t : ℕ) : ℝ :=
  Real.log (Fintype.card (A t)) / Real.log 2

def totalBits (g : Diagram) (A : ℕ → Type) [size : ∀ t, Fintype (A t)]
    (F ts : List ℕ) : ℝ :=
  (ts.map fun t => if g.dir t ∈ F then sendCost A t else 0).sum

/-- A finite alphabet is specified for every scheduled transmission.
The bound counts transmissions individually, not after any coding of the
whole tape. The alphabet family can use singleton alphabets after the run. -/
def FitsTransmissions {Ω : Type} (g : Diagram) (v : ℕ → Ω → ℕ)
    (edges : List (Link ℝ)) (c : Link ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ (A : ℕ → Type) (size : ∀ t, Fintype (A t)) (f : ∀ t, Ω → A t),
    (∀ t < g.length, ∀ x y, f t x = f t y → agree v (g.payload t) x y) ∧
      ∀ e ∈ edges, @totalBits g A size e.dirs g.events ≤ (N : ℝ) * c e

variable {g : Diagram} {Ω : Type} {v : ℕ → Ω → ℕ}

theorem pack_tape [Nonempty Ω] {A : ℕ → Type} [∀ t, Fintype (A t)] (f : ∀ t, Ω → A t)
    (enc : ∀ t < g.length, ∀ x y, f t x = f t y → agree v (g.payload t) x y)
    (F ts : List ℕ) (valid : ∀ t ∈ ts, t < g.length) :
    ∃ (B : Type) (size : Fintype B) (b : Ω → B),
      (∀ x y, b x = b y → agree v (g.tape F ts) x y) ∧
        Real.log (@Fintype.card B size) / Real.log 2 = totalBits g A F ts := by
  induction ts with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => (),fun x y _ => agree_empty v x y,?_⟩
    simp [totalBits]
  | cons t ts ih =>
    obtain ⟨B,size,b,agreeB,cost⟩ := ih (fun u hu => valid u (List.mem_cons_of_mem t hu))
    letI : Fintype B := size
    have step : totalBits g A F (t :: ts) =
        (if g.dir t ∈ F then sendCost A t else 0) + totalBits g A F ts := by
      simp only [totalBits,List.map_cons,List.sum_cons]
    by_cases ht : g.dir t ∈ F
    · refine ⟨A t × B,inferInstance,fun x => (f t x,b x),?_,?_⟩
      · intro x y eq
        rw [Diagram.tape,if_pos ht,agree_join]
        exact ⟨agreeB x y (congrArg Prod.snd eq),
          enc t (valid t List.mem_cons_self) x y (congrArg Prod.fst eq)⟩
      · letI : Nonempty B := Nonempty.map b inferInstance
        letI : Nonempty (A t) := Nonempty.map (f t) inferInstance
        have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have ha : (Fintype.card (A t) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [step,if_pos ht,Fintype.card_prod,Nat.cast_mul,Real.log_mul ha hb,add_div,cost]
        rfl
    · refine ⟨B,size,b,?_,?_⟩
      · rw [Diagram.tape,if_neg ht]
        exact agreeB
      · rw [step,if_neg ht,zero_add,cost]

theorem FitsTransmissions.toAlphabet [Nonempty Ω]
    {edges : List (Link ℝ)} {c : Link ℝ → ℝ} {N : ℕ}
    (fit : FitsTransmissions g v edges c N) :
    FitsAlphabet g v edges c N := by
  obtain ⟨A,size,f,enc,cap⟩ := fit
  letI : ∀ t, Fintype (A t) := size
  intro e he
  obtain ⟨B,s,b,ok,cost⟩ := pack_tape f enc e.dirs g.events (by
    intro t ht
    exact List.mem_range.mp (List.mem_reverse.mp ht))
  exact ⟨B,s,b,ok,cost.trans_le (cap e he)⟩

/-- The operational closure using the separate transmission alphabets. -/
def BlockRates (base : Diagram) (edges : List (Link ℝ)) (c : Link ℝ → ℝ)
    (t : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (g : Diagram) (Ω : Type) (inst : Fintype Ω) (μ : @Law Ω inst)
      (v : ℕ → Ω → ℕ) (N : ℕ),
    SameGraph base g ∧ @Executes Ω inst g μ v ∧ 0 < N ∧ FitsTransmissions g v edges c N ∧
    ∀ i ∈ base.ids, (N : ℝ) * (t i - δ) ≤ (@Diagram.data Ω inst g μ v).r i

theorem BlockRates.achievable {base : Diagram} {edges : List (Link ℝ)}
    {c : Link ℝ → ℝ} {t : ℕ → ℝ} (h : BlockRates base edges c t) :
    Achievable base edges c t := by
  intro δ hδ
  obtain ⟨g,Ω,inst,μ,v,N,s,run,n,fit,near⟩ := h δ hδ
  letI : Fintype Ω := inst
  letI : Nonempty Ω := μ.nonempty
  refine ⟨g,Ω,inst,μ,v,N,s,run,n,fit.toAlphabet,?_⟩
  intro i hi
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ (by exact_mod_cast n : (0 : ℝ) < N)).mpr
  rw [mul_comm]
  exact near i hi

#print axioms pack_tape
#print axioms BlockRates.achievable
end PaperTools.Pairing
