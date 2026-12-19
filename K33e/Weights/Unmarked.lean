import K33e.Small.Five
import K33e.Weights.Augmented
import K33e.Decomposition.Disconnected
import K33e.Information.CommunicationCost

/-! End blocks without active edges and the transfer back from relay vertices. -/
namespace K33e.Protection

open Point
variable {V : Type} {G M : Graph V} {d : V → V → ℝ}

private theorem no_probes (none : ∀ x y, ¬ M x y)
    (ps : List (Point V ℝ)) (valid : ∀ p ∈ ps, Allowed d (fun _ => True) M p) :
    ∃ xs : List V, ps = xs.map old := by
  induction ps with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    obtain ⟨xs,h⟩ := ih (fun q hq => valid q (List.mem_cons_of_mem _ hq))
    have h₀ := valid p List.mem_cons_self
    cases p with
    | old x => exact ⟨x::xs,by rw [h,List.map_cons]⟩
    | probe i a b t => exact False.elim (none a b h₀.2.2.1)

theorem Certified.unmarked (small : AtMost V 5) (m : Metric d) (none : ∀ x y, ¬ M x y) :
    Certified d G M := by
  obtain ⟨nodes,n,all⟩ := small
  obtain ⟨k,r,pos,tax,diam,tight⟩ := Five.small_good nodes all n m
  refine ⟨k,r,⟨pos,fun x _ => tax x,fun x y e => False.elim (none x y e),?_⟩,
    fun x y _ ne => tight x y ne⟩
  intro ps nd valid
  obtain ⟨xs,rfl⟩ := no_probes none ps valid
  have nodup : xs.Nodup := nd.of_map _
  unfold Pays
  rw [score_old]
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      exact (m.nonneg x x).trans (diam _ nodup x List.mem_cons_self x List.mem_cons_self)
  · intro p hp q hq _
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    exact diam _ nodup y hy x hx

theorem Certified.priceBound (h : Certified d G M) (finite : Enumerated V) (m : Metric d) :
    Protocol.PriceBound G d := by
  classical
  obtain ⟨nodes,all⟩ := finite
  obtain ⟨k,r,j,t⟩ := h
  have c := Entropy.from_diameter nodes.dedup (List.nodup_dedup _)
    (fun x => List.mem_dedup.mpr (all x)) m j.weights
    (fun xs nd => j.diameter m xs nd (fun _ _ => trivial)) t
  intro I A sessions src dst bits err es p
  exact Transcript.priceBound c (fun x => List.mem_dedup.mpr (all x)) p

theorem Augmented.priceBound (h : Augmented d G M) : Protocol.PriceBound G d := by
  obtain ⟨W,D,H,N,f,finite,m,c,_,iso,_,send⟩ := h
  have p : Protocol.PriceBound H D := by
    intro I A sessions src dst bits err es run
    exact c.priceBound finite m run
  have b : Protocol.PriceBound G (fun x y => D (f x) (f y)) := p.pull f
    (fun x y e => (send x y e).relay m)
  rw [show (fun x y => D (f x) (f y)) = d from funext fun x => funext (iso x)] at b
  exact @b

end K33e.Protection
