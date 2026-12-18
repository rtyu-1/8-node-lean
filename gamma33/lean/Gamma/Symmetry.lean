import Gamma.Orbit
import Gamma.Relabel

/-!
For each normalized code, sum its rank and charge coordinates over all
relabellings that preserve the two supports and their prices. Every
summand has the original cost gap, so no division by the source entropy
or by the number of symmetries is needed.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.Metric
variable {m : NCC41.Metric}

namespace Orbit

private theorem cost_rename {ps : Array (ℕ × ℕ)} {f : ℕ → ℕ} {t : Tape} (H : Rank)
    (ok : Respects m ps f) (bound : On (Link ps) t) :
    cost H (fun u v => (m.dist u v : ℝ)) (t.map (rename f)) =
    cost H (fun u v => (m.dist u v : ℝ)) t := by
  rw [cost,cost,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply,rename,(ok _ _ (bound a ha)).2]

private theorem sum_rename {f : ℕ → ℕ} {t : Tape} {x y b : ℕ} (H : Rank)
    (h : ∀ a ∈ t, sel b x a ↔ sel b y (rename f a)) :
    total H (sel b x) t = total H (sel b y) (t.map (rename f)) := by
  rw [total,total,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact if_congr (h a ha) rfl rfl

private theorem transport {p : Array ℕ} {x y : ℕ} {a : Auto m}
    (bits : carries m p x y = true)
    (act : ∀ u, u < m.n → a.f u = p.getD u u)
    (d e : State m) (hh : e.H = d.H)
    (hs : e.s = d.s.map (rename a.f)) (hp : e.p = d.p.map (rename a.f)) :
    d.h x = e.h y ∧ d.units x = e.units y := by
  have eq (b : ℕ) (w : Packet) (hw : (b,w.src,w.dst) ∈ pairs m) :
      sel b x w ↔ sel b y (rename a.f w) := by
    have ⟨_,hu,hv⟩ := d.bounds hw
    have z := beq_iff_eq.mp (List.all_eq_true.mp bits _ hw)
    change x.testBit (key b w.src w.dst) = true ↔
      y.testBit (key b (a.f w.src) (a.f w.dst)) = true
    rw [act _ hu,act _ hv,z]
  have src (w : Packet) (hw : w ∈ d.s) :=
    eq 0 w (source_mem d hw)
  have send (w : Packet) (hw : w ∈ d.p) :=
    eq 256 w (wire_mem d hw)
  constructor
  · rw [State.h,State.h,State.obs,State.obs,hh,hs,hp,see_rename,see_rename,
        PacketIO.see_eq src,PacketIO.see_eq send]
  · rw [State.units,State.units,hh,hs,hp,sum_rename d.H src,sum_rename d.H send]

private theorem reindex (D : Auto m → State m) (a : Auto m) (X Y : State m → ℝ)
    (ok : ∀ b, X (D b) = Y (D (shift a b))) :
    (((all m).map D).map X).sum = (((all m).map D).map Y).sum := by
  refine Eq.trans ?_ (((shift_perm a).map D).map Y).sum_eq
  simp only [List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun b _ => ok b

end Orbit

open Orbit

theorem symmetrize (c : State m) :
    ∃ cs : List (State m), cs ≠ [] ∧ (∀ d ∈ cs, d.costGap = c.costGap) ∧
      ∀ (p : Array ℕ) (x y : ℕ), autoOK m p = true → carries m p x y = true →
        (cs.map (fun d => d.h x)).sum = (cs.map (fun d => d.h y)).sum ∧
        (cs.map (fun d => d.units x)).sum = (cs.map (fun d => d.units y)).sum := by
  have exists_state (a : Auto m) :=
    relabel c a.f a.inj (fun u v l => (a.demand u v l).1) (fun u v l => (a.wire u v l).1)
  let D := fun a : Auto m => Classical.choose (exists_state a)
  have spec (a : Auto m) :
      (D a).H = c.H ∧ (D a).s = c.s.map (rename a.f) ∧ (D a).p = c.p.map (rename a.f) :=
    Classical.choose_spec (exists_state a)
  refine ⟨(all m).map D,?_,?_,?_⟩
  · have mem := List.mem_map_of_mem (f := D) (mem_all (identity m))
    intro h
    rw [h] at mem
    cases mem
  · intro d hd
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hh,hs,hp⟩ := spec a
    rw [State.costGap,State.costGap,hh,hs,hp,
        cost_rename c.H a.demand c.hs,cost_rename c.H a.wire c.hp]
  · intro p x y ok bits
    obtain ⟨a,act⟩ := from_test c ok
    have match_both (b : Auto m) :
        (D b).h x = (D (shift a b)).h y ∧ (D b).units x = (D (shift a b)).units y := by
      have ⟨hh,hs,hp⟩ := spec b
      have ⟨hh',hs',hp'⟩ := spec (shift a b)
      apply transport bits act _ _ (hh'.trans hh.symm)
      · rw [hs',hs,List.map_map]
        rfl
      · rw [hp',hp,List.map_map]
        rfl
    exact ⟨reindex D a _ _ (fun b => (match_both b).1),
      reindex D a _ _ (fun b => (match_both b).2)⟩

#print axioms symmetrize

end PaperTools.Net.Gamma
