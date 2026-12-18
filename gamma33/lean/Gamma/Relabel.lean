import Gamma.State

/-!
Relabelling changes only the endpoints of packets. The original rank and
all packet masks are retained. Local views at every prefix are unchanged.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma

def rename (f : ℕ → ℕ) (a : Packet) : Packet := ⟨f a.src, f a.dst, a.msg⟩

theorem see_rename (f : ℕ → ℕ) (P : Packet → Prop) (s : Tape) :
    see P (s.map (rename f)) = see (fun a => P (rename f a)) s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.map_cons, see, see, ih]; rfl

private theorem view_rename (f : ℕ → ℕ) (inj : Function.Injective f)
    (s p : Tape) (u : ℕ) :
    view (s.map (rename f)) (p.map (rename f)) (f u) = view s p u := by
  simp only [view, see_rename, touches, rename, inj.eq_iff]
  rfl

/-- An injective relabelling preserving both allowed pair sets carries a
normalized protocol to a normalized protocol on the same network. -/
theorem relabel {m : NCC41.Metric} (c : State m) (f : ℕ → ℕ)
    (inj : Function.Injective f)
    (hs : ∀ u v, NCC41.Metric.Link m.demands u v → NCC41.Metric.Link m.demands (f u) (f v))
    (hp : ∀ u v, NCC41.Metric.Link m.edges u v → NCC41.Metric.Link m.edges (f u) (f v)) :
    ∃ d : State m, d.H = c.H ∧ d.s = c.s.map (rename f) ∧ d.p = c.p.map (rename f) := by
  refine ⟨⟨c.H, c.s.map (rename f), c.p.map (rename f), ⟨c.run.laws, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, c.valid⟩, rfl, rfl, rfl⟩
  · intro P
    rw [see_rename, c.run.ind, total, total, List.map_map]
    rfl
  · intro l a r h
    obtain ⟨b,t,eq,rfl,ht⟩ := List.map_eq_append_iff.mp h
    obtain ⟨u,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp ht
    change Knows c.H (view _ _ (f u.src)) u.msg
    rw [view_rename f inj]
    exact c.run.send b u w eq
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    change Knows c.H (view _ _ (f u.dst)) u.msg
    rw [view_rename f inj]
    exact c.run.read u hu
  · intro l a r h
    obtain ⟨b,t,eq,rfl,ht⟩ := List.map_eq_append_iff.mp h
    obtain ⟨u,w,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp ht
    change NCC41.ZeroRecovery.cond c.H u.msg (view _ _ (f u.dst)) = c.H u.msg
    rw [view_rename f inj]
    exact c.fresh b u w eq
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact hs _ _ (c.hs u hu)
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact hp _ _ (c.hp u hu)

end PaperTools.Net.Gamma
