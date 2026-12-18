import Gamma.Automorphism
import Gamma.Info
import Gamma.Units

/-! The symmetry group is a finite family of injections of the vertex labels.
Its action fixes labels outside the metric. An injection that preserves the
oriented supports and their prices acts bijectively on this finite family
by postcomposition. This avoids assuming an orbit table or its cardinality. -/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.Metric

namespace Orbit

variable {m : NCC41.Metric}

def Respects (m : NCC41.Metric) (ps : Array (ℕ × ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ u v, Link ps u v → Link ps (f u) (f v) ∧ m.dist (f u) (f v) = m.dist u v

structure Auto (m : NCC41.Metric) where
  f : ℕ → ℕ
  inj : Function.Injective f
  range : ∀ u, u < m.n → f u < m.n
  fixes : ∀ u, m.n ≤ u → f u = u
  demand : Respects m m.demands f
  wire : Respects m m.edges f

theorem Auto.ext {a b : Auto m} (h : ∀ u, a.f u = b.f u) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

def identity (m : NCC41.Metric) : Auto m :=
  ⟨id,Function.injective_id,fun _ h => h,fun _ _ => rfl,
   fun _ _ h => ⟨h,rfl⟩,fun _ _ h => ⟨h,rfl⟩⟩

def shift (a b : Auto m) : Auto m :=
  ⟨a.f ∘ b.f,a.inj.comp b.inj,
    fun u h => a.range _ (b.range u h),
    fun u h => by rw [Function.comp_apply,b.fixes u h,a.fixes u h],
    fun u v h => by
      obtain ⟨l,e⟩ := b.demand u v h
      obtain ⟨l',e'⟩ := a.demand _ _ l
      exact ⟨l',e'.trans e⟩,
    fun u v h => by
      obtain ⟨l,e⟩ := b.wire u v h
      obtain ⟨l',e'⟩ := a.wire _ _ l
      exact ⟨l',e'.trans e⟩⟩

instance (m : NCC41.Metric) : Finite (Auto m) := by
  let restrict : Auto m → Fin m.n → Fin m.n :=
    fun a u => ⟨a.f u.val,a.range _ u.isLt⟩
  refine Finite.of_injective restrict ?_
  intro a b h
  apply Auto.ext
  intro u
  by_cases hu : u < m.n
  · exact congrArg Fin.val (congrFun h ⟨u,hu⟩)
  · exact (a.fixes u (le_of_not_gt hu)).trans (b.fixes u (le_of_not_gt hu)).symm

def all (m : NCC41.Metric) : List (Auto m) :=
  letI := Fintype.ofFinite (Auto m)
  Finset.univ.toList

theorem mem_all (a : Auto m) : a ∈ all m := by
  letI := Fintype.ofFinite (Auto m)
  exact Finset.mem_toList.mpr (Finset.mem_univ a)

theorem shift_perm (a : Auto m) : ((all m).map (shift a)).Perm (all m) := by
  have hi : Function.Injective (shift a) := by
    intro b c h
    apply Auto.ext
    intro u
    exact a.inj (congrArg (fun d : Auto m => d.f u) h)
  have nd : (all m).Nodup := by
    letI := Fintype.ofFinite (Auto m)
    exact Finset.univ.nodup_toList
  apply (List.perm_ext_iff_of_nodup (nd.map hi) nd).mpr
  intro b
  refine ⟨fun _ => mem_all b,fun _ => ?_⟩
  obtain ⟨c,h⟩ := Finite.injective_iff_surjective.mp hi b
  exact List.mem_map.mpr ⟨c,mem_all c,h⟩

def action (m : NCC41.Metric) (p : Array ℕ) (u : ℕ) :=
  if u < m.n then p.getD u u else u

private theorem respects {ps : Array (ℕ × ℕ)} {p : Array ℕ}
    (test : mapsLinks m p ps = true)
    (bounds : ∀ u v, Link ps u v → u < m.n ∧ v < m.n) :
    Respects m ps (action m p) := by
  intro u v h
  have ok := List.all_eq_true.mp test _ (oriented_mem h)
  simp only [Bool.and_eq_true,Bool.or_eq_true,Array.contains_iff_mem,beq_iff_eq] at ok
  rw [action,action,if_pos (bounds u v h).1,if_pos (bounds u v h).2]
  exact ok

theorem from_test (c : State m) {p : Array ℕ} (test : autoOK m p = true) :
    ∃ a : Auto m, ∀ u, u < m.n → a.f u = p.getD u u := by
  unfold autoOK at test
  obtain ⟨pdm,ed⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨pts,dm⟩ := Bool.and_eq_true_iff.mp pdm
  have acts (u : ℕ) (h : u < m.n) : action m p u = p.getD u u := if_pos h
  have rng (u : ℕ) (h : u < m.n) : action m p u < m.n := by
    have ok := List.all_eq_true.mp pts u (List.mem_range.mpr h)
    rw [acts u h]
    exact Nat.lt_of_succ_le (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1)
  have fix (u : ℕ) (h : m.n ≤ u) : action m p u = u := if_neg (not_lt.mpr h)
  have inj : Function.Injective (action m p) := by
    intro u v e
    by_cases hu : u < m.n
    · by_cases hv : v < m.n
      · have ok := List.all_eq_true.mp pts u (List.mem_range.mpr hu)
        have diff := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 v (List.mem_range.mpr hv)
        rw [acts u hu,acts v hv] at e
        simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at diff
        exact diff.resolve_right (fun hn => hn e)
      · rw [fix v (le_of_not_gt hv)] at e
        exact (hv (e ▸ rng u hu)).elim
    · rw [fix u (le_of_not_gt hu)] at e
      by_cases hv : v < m.n
      · exact (hu (e.symm ▸ rng v hv)).elim
      · exact e.trans (fix v (le_of_not_gt hv))
  refine ⟨⟨_,inj,rng,fix,respects dm ?_,respects ed ?_⟩,acts⟩
  · intro u v h
    exact (c.bounds (e := (0,u,v)) (List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : ℕ × ℕ => (0,t.1,t.2)) (oriented_mem h)))).2
  · intro u v h
    exact (c.bounds (e := (256,u,v)) (List.mem_append_right _
      (List.mem_map_of_mem (f := fun t : ℕ × ℕ => (256,t.1,t.2)) (oriented_mem h)))).2

end Orbit
end PaperTools.Net.Gamma
