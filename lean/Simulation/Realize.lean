import Simulation.Replay
import Contraction.Decoding

/-!
# Realizing successful histories as a causal child code

Every successful input tuple is assigned one supported realization.
Different tuples may select different realizations. The proof below shows
the transmitted tags and the two copies of each reconstructed symbol agree
whenever the permitted local views agree. No party needs access to the
choice of a global realization.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback
open Diagram NCC41.ZeroRecovery NCC41.Paper.Bound NCC41.Paper.Constructive

variable {Ω : Type} {g : Diagram} {v : ℕ → Ω → ℕ} {a : Child ℝ}
  {K L : Bits} {n : ℕ} {S : (Fin n → Ω) → Prop}

private theorem packet_local {x z y : Ω → Ω} {budget : ℝ} (h : Packet x z y S budget) :
    ∃ (B : ℕ) (col : (Fin n → Ω) → ℕ),
      0 < B ∧ Real.log B / Real.log 2 ≤ budget ∧
      ∀ b, S b → col b < B ∧
        ∀ b', S b' →
        (x ∘ b = x ∘ b' → col b = col b' ∧ y ∘ b = y ∘ b') ∧
        (z ∘ b = z ∘ b' → col b = col b' → y ∘ b = y ∘ b') := by
  obtain ⟨B,pos,cost,enc,dec,good⟩ := h
  refine ⟨B,fun b => (enc (x ∘ b)).1.val,pos,cost,?_⟩
  intro b hb
  refine ⟨(enc (x ∘ b)).1.isLt,?_⟩
  intro b' hb'
  constructor
  · intro eq
    dsimp only
    rw [← (good b hb).1,← (good b' hb').1,eq]
    exact ⟨rfl,rfl⟩
  · intro eq tag
    have ct : (enc (x ∘ b)).1 = (enc (x ∘ b')).1 := Fin.ext tag
    rw [← (good b hb).2,← (good b' hb').2,eq,ct]

private theorem tape_agree {i j : Ω} (F ts : List ℕ)
    (ok : ∀ r ∈ ts, g.dir r ∈ F → agree v (g.payload r) i j) :
    agree v (g.tape F ts) i j := by
  induction ts with
  | nil => exact agree_empty _ _ _
  | cons r rs ih =>
    have prev := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    rw [Diagram.tape]
    split
    · exact (agree_join _ _ _ _ _).mpr ⟨prev,ok r List.mem_cons_self (by assumption)⟩
    · exact prev

private theorem inputs_agree {i j : Ω} (f : ℕ → Mask) (keep : Bits) (ids : List ℕ)
    (ok : ∀ r ∈ ids, keep r = true → agree v (f r) i j) :
    agree v (Data.collect f keep ids) i j := by
  induction ids with
  | nil => exact agree_empty _ _ _
  | cons r rs ih =>
    rw [Data.collect, agree_join]
    refine ⟨?_,ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))⟩
    split
    · exact ok r List.mem_cons_self (by assumption)
    · exact agree_empty _ _ _

private def copies (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ)
    (rep : (ℕ → Fin n → Ω) → Fin n → Ω) (t : ℕ) (w : ℕ → Fin n → Ω) :=
  sym g v a t ∘ rep w

variable {rep : (ℕ → Fin n → Ω) → Fin n → Ω}
    {t b : ℕ} {w w' : ℕ → Fin n → Ω} {D : ℕ → Finset (Fin n → Ω)}

private theorem boundary_agree (geo : Geometry g a)
    (h : viewEq g a (copies g v a rep) t b w w') (j : Fin n) :
    agree v (g.tape (a.boundary b) (earlier t)) (rep w j) (rep w' j) := by
  apply tape_agree
  intro r hr member
  have lt := List.mem_range.mp (List.mem_reverse.mp hr)
  have eq : sym g v a r (rep w j) = sym g v a r (rep w' j) :=
    congrFun (h.2 r lt member) j
  rw [sym,obs_eq,if_pos ((geo.boundary _ _).mp member).1] at eq
  exact eq

private theorem agree_local (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (fixed : ∀ i ∈ g.ids, active K L i = false → (D i).card = 1)
    (hw : ∀ i ∈ g.ids, L i = true → w i = obs v (g.value i) ∘ rep w)
    (hw' : ∀ i ∈ g.ids, L i = true → w' i = obs v (g.value i) ∘ rep w')
    (vw : valid g D w) (vw' : valid g D w')
    (h : viewEq g a (copies g v a rep) t b w w') :
    localObs g v a K L t b ∘ rep w = localObs g v a K L t b ∘ rep w' := by
  funext j
  rw [Function.comp_apply,Function.comp_apply,localObs,obs_eq,agree_join]
  refine ⟨boundary_agree geo h j,?_⟩
  apply inputs_agree
  intro i hi known
  obtain ⟨li,eq⟩ : L i = true ∧ w i = w' i := by
    split at known
    · exact ⟨known,h.1 i hi (by assumption)⟩
    · have off : active K L i = false := by simp [active,known]
      exact ⟨ordered i hi known,Finset.card_le_one.mp (fixed i hi off).le _ (vw i hi) _ (vw' i hi)⟩
  rw [hw i hi li,hw' i hi li] at eq
  exact (obs_eq v (g.value i) _ _).mp (congrFun eq j)

theorem realize {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω}
    {v : ℕ → Ω → ℕ} {a : Child ℝ} {K L : Bits} {n : ℕ}
    {S : (Fin n → Ω) → Prop} {rates : ℕ → ℝ} {d : ℝ}
    (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (cross : ∀ i ∈ g.ids, K i ≠ L i → a.block (node (g.src i)) ≠ a.block (node (g.dst i)))
    (pack : replay g v a K L S rates d)
    (support : ∀ b, S b → ∀ j, 0 < μ.p (b j))
    (D : ℕ → Finset (Fin n → Ω))
    (fixed : ∀ i ∈ g.ids, active K L i = false → (D i).card = 1) :
    ∃ wires tag mem, permittedLoad g a rates n d wires ∧
      Trace g a D (matchesInputs g v L S) wires tag mem := by
  letI : Nonempty Ω := μ.nonempty
  let rep : (ℕ → Fin n → Ω) → Fin n → Ω :=
    fun w => if hw : matchesInputs g v L S w then Classical.choose hw
             else fun _ => Classical.arbitrary Ω
  have rep_ok (w) (hw : matchesInputs g v L S w) :
      S (rep w) ∧ ∀ i ∈ g.ids, L i = true → w i = obs v (g.value i) ∘ rep w := by
    dsimp only [rep]
    rw [dif_pos hw]
    exact Classical.choose_spec hw
  let x := fun t => localObs g v a K L t (a.block (node (g.sender (g.dir t))))
  let z := fun t => localObs g v a K L t (a.block (node (g.receiver (g.dir t))))
  have choose_wire (t : ℕ) : ∃ (B : ℕ) (col : (Fin n → Ω) → ℕ), t < g.length →
      0 < B ∧ Real.log B / Real.log 2 ≤ (n : ℝ) * (rates t + d) ∧
      ∀ b, S b → col b < B ∧
        ∀ b', S b' →
          (x t ∘ b = x t ∘ b' → col b = col b' ∧ sym g v a t ∘ b = sym g v a t ∘ b') ∧
          (z t ∘ b = z t ∘ b' → col b = col b' → sym g v a t ∘ b = sym g v a t ∘ b') := by
    by_cases ht : t < g.length
    · obtain ⟨B,col,h⟩ := packet_local (pack t ht)
      exact ⟨B,col,fun _ => h⟩
    · exact ⟨1,fun _ => 0,fun lt => False.elim (ht lt)⟩
  choose wires color feasible using choose_wire
  refine ⟨wires,fun t w => color t (rep w), copies g v a rep,?_,?_⟩
  · exact fun t ht _ => ⟨(feasible t ht).1,(feasible t ht).2.1⟩
  constructor
  · intro t ht _ w hw _
    exact ((feasible t ht).2.2 _ (rep_ok w hw).1).1
  · intro t ht _ w w' hw hw' vw vw' view
    obtain ⟨ok,hs⟩ := rep_ok w hw
    obtain ⟨ok',hs'⟩ := rep_ok w' hw'
    exact (((feasible t ht).2.2 _ ok).2 _ ok').1
      (agree_local geo ordered fixed hs hs' vw vw' view)
  · intro t ht _ w w' hw hw' vw vw' view tag
    obtain ⟨ok,hs⟩ := rep_ok w hw
    obtain ⟨ok',hs'⟩ := rep_ok w' hw'
    exact (((feasible t ht).2.2 _ ok).2 _ ok').2
      (agree_local geo ordered fixed hs hs' vw vw' view) tag
  · intro i hi w w' hw hw' vw vw' view
    cases bit : active K L i with
    | false => exact Finset.card_le_one.mp (fixed i hi bit).le _ (vw i hi) _ (vw' i hi)
    | true =>
      simp only [active,Bool.and_eq_true,Bool.not_eq_true'] at bit
      have diff : K i ≠ L i := by simp [bit.1,bit.2]
      obtain ⟨ok,hs⟩ := rep_ok w hw
      obtain ⟨ok',hs'⟩ := rep_ok w' hw'
      rw [hs i hi bit.2, hs' i hi bit.2]
      funext j
      exact (obs_eq v (g.value i) _ _).mpr
        (recovered run geo hi (cross i hi diff) (support _ ok j) (support _ ok' j)
          (boundary_agree geo view j))

#print axioms realize
end PaperTools.Feedback
