import Simulation.Witness
import Contraction.Innovation
import Entropy.NoiseBudget

/-!
# Physical observations give the stages of a feedback simulation

One representative is used for each observable fiber. Only equality
of those representatives matters. At a transmission internal to a
single block, the cross-block symbol is constant and the price is zero.
-/
noncomputable section
namespace PaperTools.Feedback
open Diagram NCC41.ZeroRecovery NCC41.Paper.Bound NCC41.Paper.Constructive

variable {Ω : Type}

def fiberClass (v : ℕ → Ω → ℕ) (m : Mask) : Setoid Ω :=
  ⟨agree v m,agree_equiv v m⟩

def obs (v : ℕ → Ω → ℕ) (m : Mask) (w : Ω) : Ω :=
  (Quotient.mk (fiberClass v m) w).out

def past (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (L : Bits) (t : ℕ) :=
  obs v (Innovation.globalState g a L t)

def localObs (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (K L : Bits) (t b : ℕ) :=
  obs v (join (g.tape (a.boundary b) (earlier t))
    (Data.collect g.value (fun i => if a.block (node (g.src i)) = b then L i else K i) g.ids))

def sym (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (t : ℕ) :=
  obs v (if g.dir t ∈ a.dirs then g.payload t else [])

def price [Fintype Ω] (g : Diagram) (μ : Law Ω) (v : ℕ → Ω → ℕ)
    (a : Child ℝ) (K L : Bits) (t : ℕ) : ℝ :=
  let p := g.data μ v
  let d := g.dir t
  if d ∈ a.dirs then
    p.chargeAt t (p.obs d t (a.boundary (a.block (p.receiver d))) K) -
      p.chargeAt t (p.obs d t (a.boundary (a.block (p.sender d))) L)
  else 0

theorem obs_eq (v : ℕ → Ω → ℕ) (m : Mask) (i j : Ω) :
    obs v m i = obs v m j ↔ agree v m i j := by
  constructor
  · intro eq
    apply Quotient.exact (s := fiberClass v m)
    exact (Quotient.out_eq _).symm.trans
      ((congrArg (Quotient.mk (fiberClass v m)) eq).trans (Quotient.out_eq _))
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := fiberClass v m) h)

theorem entropy_obs [Fintype Ω] (μ : Law Ω) (v : ℕ → Ω → ℕ) (m : Mask) :
    entropy μ (obs v m) = ent μ v m :=
  H_congr μ (obs_eq v m)

theorem residual_obs [Fintype Ω] (μ : Law Ω) (v : ℕ → Ω → ℕ) (m n : Mask) :
    residual μ (obs v m) (obs v n) = NCC41.ZeroRecovery.cond (ent μ v) n m := by
  rw [residual,entropy_obs,NCC41.ZeroRecovery.cond]
  apply congrArg (fun r => r - ent μ v m)
  apply H_congr
  intro i j
  simp only [same,Prod.mk.injEq,obs_eq,agree_join]

variable {g : Diagram} {v : ℕ → Ω → ℕ} {a : Child ℝ} {K L : Bits}

theorem progression (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (L : Bits)
    (t : ℕ) (i j : Ω) :
    past g v a L (t+1) i = past g v a L (t+1) j ↔
    past g v a L t i = past g v a L t j ∧ sym g v a t i = sym g v a t j := by
  have next : earlier (t + 1) = t :: earlier t := by
    simp only [earlier,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
  unfold past sym Innovation.globalState Innovation.context
  rw [obs_eq,obs_eq,obs_eq,next,Diagram.tape]
  by_cases h : g.dir t ∈ a.dirs
  · rw [if_pos h,if_pos h,join_swap,agree_join]
  · rw [if_neg h,if_neg h]
    exact ⟨fun p => ⟨p,agree_empty _ _ _⟩, And.left⟩

variable [Fintype Ω] {μ : Law Ω}

theorem local_of_past (μ : Law Ω) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true)
    (t b : ℕ) (i j : Ω) (eq : past g v a L t i = past g v a L t j) :
    localObs g v a K L t b i = localObs g v a K L t b j := by
  have law := Innovation.local_join_global (μ := μ) (v := v) geo ordered t b
  rw [past,obs_eq] at eq
  rw [localObs,obs_eq]
  exact ((agree_join v _ _ i j).mp (law.symm ▸ eq :
    agree v (join (Innovation.globalState g a L t)
      (Innovation.localState g (g.data μ v) a K L t b)) i j)).2

private theorem residual_empty (μ : Law Ω) (v : ℕ → Ω → ℕ) (m : Mask) :
    residual μ (obs v m) (obs v []) = 0 := by
  rw [residual_obs,NCC41.ZeroRecovery.cond,join_zero,sub_self]

theorem stage (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true) (t : ℕ) (ht : t < g.length) :
    Stage μ (past g v a L t)
      (localObs g v a K L t (a.block (node (g.sender (g.dir t)))))
      (localObs g v a K L t (a.block (node (g.receiver (g.dir t)))))
      (sym g v a t) (past g v a L (t+1)) (price g μ v a K L t) := by
  refine ⟨local_of_past μ geo ordered t _,local_of_past μ geo ordered t _,
    progression g v a L t,?_,?_,?_⟩
  · unfold sym localObs past
    by_cases hd : g.dir t ∈ a.dirs
    · rw [if_pos hd,residual_obs,residual_obs]
      have step := Innovation.step run geo ordered hd (NoiseBudget.mem_directions_iff.mpr ⟨ht,rfl⟩)
      exact step.send.symm.trans step.globalEq
    · rw [if_neg hd,residual_empty,residual_empty]
  · unfold sym localObs
    simp only [price]
    by_cases hd : g.dir t ∈ a.dirs
    · rw [if_pos hd,if_pos hd,residual_obs,residual_obs]
      have step := Innovation.step run geo ordered hd (NoiseBudget.mem_directions_iff.mpr ⟨ht,rfl⟩)
      have eq : g.receiver (g.dir t) = g.target (g.dir t) := (if_pos (g.used t ht)).symm
      rw [eq]
      exact congrArg₂ (· - ·) step.recv step.send
    · rw [if_neg hd,if_neg hd,residual_empty,residual_empty,sub_self]
  · simp only [price]
    split
    · rename_i hd
      exact (Innovation.step run geo ordered hd (NoiseBudget.mem_directions_iff.mpr ⟨ht,rfl⟩)).nonneg
    · exact le_rfl

#print axioms obs_eq
#print axioms stage
end PaperTools.Feedback
