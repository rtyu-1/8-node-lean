import Simulation.Books
import Simulation.Stages

/-!
# Independent source words

The source factorization is assumed on observed one-sample fibers only.
We turn it into an expectation identity for a single source and a
bundle of other sources, tensorize over time, then peel off the source
indices in the order used by the iterated average.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open NCC41.ZeroRecovery NCC41.Paper.Constructive

variable {Ω : Type} [Fintype Ω]

theorem integrate_marg (μ : Law Ω) (x : Ω → Ω) (f : Ω → ℝ) :
    (∑ b, (marg μ x).p b * f b) = ∑ w, μ.p w * f (x w) := by
  simp only [marg,fiber,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [ite_mul]

theorem entropy_marg (μ : Law Ω) (x : Ω → Ω) :
    entropy (marg μ x) id = entropy μ x := by
  have point (b : Ω) : mass (marg μ x) (same id) b = fiber μ x b := by
    simp [mass,same,marg]
  unfold entropy H
  simp only [point]
  rw [integrate_marg μ x (fun b => -Real.log (fiber μ x b))]
  simp only [fiber_at]

private theorem kernel_unit (μ : Law Ω) [Nonempty Ω] (y : Ω → Ω) (b : Ω) :
    (kernel μ (fun _ => ()) y ()).p b = (marg μ y).p b := by
  have one : fiber μ (fun _ => ()) () = 1 := by simp [fiber,μ.norm]
  unfold kernel
  rw [dif_pos (by rw [one]; exact zero_lt_one)]
  change fiber μ (fun i => ((),y i)) ((),b) / fiber μ (fun _ => ()) () = fiber μ y b
  rw [one,div_one]
  simp [fiber]

private theorem split_letter (μ : Law Ω) (v : ℕ → Ω → ℕ) (m s : Mask)
    (prod : ∀ a, mass μ (agree v (join m s)) a =
      mass μ (agree v m) a * mass μ (agree v s) a)
    (f : Ω → Ω → ℝ) :
    (∑ w, μ.p w * f (obs v s w) (obs v m w)) =
      ∑ w, μ.p w * ∑ b, (marg μ (obs v m)).p b * f (obs v s w) b := by
  letI : Nonempty Ω := μ.nonempty
  have unit : entropy μ (fun _ => ()) = 0 := by
    apply Eq.trans _ (H_zero μ)
    apply H_congr
    simp [same]
  have skip : entropy μ (fun w => ((),obs v m w)) = entropy μ (obs v m) := by
    apply H_congr
    simp [same]
  have pair : entropy μ (fun w => (obs v s w,obs v m w)) = ent μ v (join m s) := by
    apply H_congr
    intro i j
    simp only [same,Prod.mk.injEq,obs_eq,agree_join,and_comm]
  have h := kernel_markov μ (fun _ => ()) (obs v m) (obs v s)
    (fun _ _ _ => rfl) (by
      rw [unit,skip,pair,entropy_obs,entropy_obs,ent_product μ v m s prod]
      ring) f
  simpa only [kernel_unit] using h

private theorem split_word (μ : Law Ω) (v : ℕ → Ω → ℕ) (m s : Mask)
    (prod : ∀ a, mass μ (agree v (join m s)) a =
      mass μ (agree v m) a * mass μ (agree v s) a)
    (n : ℕ) (f : (Fin n → Ω) → (Fin n → Ω) → ℝ) :
    (∑ a, (iid μ n).p a * f (obs v s ∘ a) (obs v m ∘ a)) =
      ∑ a, (iid μ n).p a * ∑ b, (iid (marg μ (obs v m)) n).p b * f (obs v s ∘ a) b :=
  tensor μ (obs v s) (obs v m) (fun _ => marg μ (obs v m))
    (split_letter μ v m s prod) n f

private theorem average_update {A : Type} [Fintype A] (p : ℕ → Law A)
    (f : (ℕ → A) → ℝ) (J : List ℕ) (i : ℕ) (hi : i ∉ J) (b : A) (u : ℕ → A) :
    average p f J (Function.update u i b) =
      average p (fun r => f (Function.update r i b)) J u := by
  induction J generalizing u with
  | nil => rfl
  | cons j J ih =>
    have ne : i ≠ j := fun h => hi (List.mem_cons.mpr (.inl h))
    rw [average,average]
    apply Finset.sum_congr rfl
    intro a _
    rw [Function.update_comm ne,ih (fun h => hi (List.mem_cons_of_mem j h))]

omit [Fintype Ω] in
private theorem read_collected (v : ℕ → Ω → ℕ) (m : ℕ → Mask) {J : List ℕ}
    {i : ℕ} (hi : i ∈ J) (w : Ω) :
    obs v (m i) (obs v (Data.collect m (fun _ => true) J) w) = obs v (m i) w := by
  apply (obs_eq _ _ _ _).mpr
  apply Executes.collect_member v _ _ (f := m) (k := fun _ => true) hi rfl
  exact Quotient.exact (s := fiberClass v (Data.collect m (fun _ => true) J))
    (Quotient.out_eq (Quotient.mk (fiberClass v (Data.collect m (fun _ => true) J)) w))

variable {μ : Law Ω} {g : Diagram} {v : ℕ → Ω → ℕ}

private theorem peel (ind : IndependentInputs g μ v)
    (n : ℕ) {i : ℕ} (hi : i ∈ g.ids) (J : List ℕ) (sub : J ⊆ g.ids) (fresh : i ∉ J)
    (f : (ℕ → Fin n → Ω) → ℝ)
    (localF : ∀ a b, (∀ j ∈ i :: J, a j = b j) → f a = f b) :
    (∑ b, (iid (marg μ (obs v (g.value i))) n).p b *
      ∑ a, (iid μ n).p a * f (Function.update (fun j => obs v (g.value j) ∘ a) i b)) =
      ∑ a, (iid μ n).p a * f (fun j => obs v (g.value j) ∘ a) := by
  let s := Data.collect g.value (fun _ => true) J
  let row := fun (a : Fin n → Ω) j => obs v (g.value j) ∘ a
  let test := fun a b => f (Function.update (row a) i b)
  have see (a b : Fin n → Ω) :
      test (obs v s ∘ a) b = f (Function.update (row a) i b) := by
    apply localF
    intro j hj
    by_cases same : j = i
    · subst j
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne same,Function.update_of_ne same]
      funext k
      exact read_collected v g.value ((List.mem_cons.mp hj).resolve_left same) (a k)
  have original (a : Fin n → Ω) : f (Function.update (row a) i (obs v (g.value i) ∘ a)) =
      f (row a) := by
    exact congrArg f (Function.update_eq_self i (row a))
  have eq := split_word μ v (g.value i) s (ind i hi J sub fresh (fun _ => true)) n test
  simp only [see,original] at eq
  apply Eq.trans _ eq.symm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_left_comm _ _ _

private theorem average_sources (ind : IndependentInputs g μ v)
    (n : ℕ) (v₀ : ℕ → Fin n → Ω) (J : List ℕ) (sub : J ⊆ g.ids) (nd : J.Nodup)
    (f : (ℕ → Fin n → Ω) → ℝ)
    (localF : ∀ a b, (∀ i ∈ J, a i = b i) → f a = f b) :
    average (fun i => iid (marg μ (obs v (g.value i))) n) f J v₀ =
      ∑ a, (iid μ n).p a * f (fun i => obs v (g.value i) ∘ a) := by
  induction J generalizing f with
  | nil =>
    have const (a : Fin n → Ω) : f (fun i => obs v (g.value i) ∘ a) = f v₀ :=
      localF _ _ (by simp)
    simp only [average,const,← Finset.sum_mul,Law.norm,one_mul]
  | cons i J ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have tail : J ⊆ g.ids := fun _ h => sub (List.mem_cons_of_mem i h)
    rw [average]
    apply Eq.trans _ (peel ind n (sub List.mem_cons_self) J tail fresh f localF)
    apply Finset.sum_congr rfl
    intro b _
    rw [average_update _ _ J i fresh b]
    apply congrArg (_ * ·)
    apply ih tail distinct
    intro a a' eq
    apply localF
    intro j hj
    rcases List.mem_cons.mp hj with same | mem
    · subst j
      rw [Function.update_self,Function.update_self]
    · have ne : j ≠ i := fun e => fresh (e ▸ mem)
      rw [Function.update_of_ne ne,Function.update_of_ne ne,eq j mem]

/-- Drawing the individual message words independently and observing
all of them on a single iid block have the same expectation for every
test depending on the listed sessions. -/
theorem independent_words (ind : IndependentInputs g μ v)
    (n : ℕ) (v₀ : ℕ → Fin n → Ω) (f : (ℕ → Fin n → Ω) → ℝ)
    (localF : ∀ a b, (∀ i ∈ g.ids, a i = b i) → f a = f b) :
    average (fun i => iid (marg μ (obs v (g.value i))) n) f g.ids v₀ =
      ∑ a, (iid μ n).p a * f (fun i => obs v (g.value i) ∘ a) :=
  average_sources ind n v₀ g.ids (fun _ h => h) g.ids_unique f localF

#print axioms entropy_marg
#print axioms independent_words
end PaperTools.Feedback
end
