import RayProof
import Metrics.InductSites

/-! The metric, graph, packet labels and target prices come from the
same upper triangle. The only non-geometric data are row witnesses. -/
namespace PaperTools.Net.Ray

structure Entry where
  ds : Array ℕ
  sources : ℕ
  links : ℕ
  denom : ℕ
  proof : ProofTree

def Entry.metric (e : Entry) (n : ℕ) : NCC41.Metric :=
  match NCC41.Metric.make n e.ds with
  | .ok m => m
  | .error _ => ⟨0,fun _ _ => 0,#[],#[]⟩

def Entry.check (e : Entry) (n : ℕ) : Bool :=
  match NCC41.Metric.make n e.ds with
  | .error _ => false
  | .ok m => m.route == "merge" || m.route == "twohop" ||
      (m.route == "entropy" && verify m e.sources e.links e.denom e.proof)

theorem Entry.checked {n : ℕ} (e : Entry) (lo : 4 ≤ n) (hi : n ≤ 8)
    (ok : e.check n = true) : Done n [e.metric n] := by
  unfold check at ok
  unfold metric
  cases he : NCC41.Metric.make n e.ds with
  | error s => rw [he] at ok; contradiction
  | ok m =>
    rw [he] at ok
    obtain ⟨ord,valid⟩ := NCC41.Metric.make_sound he
    apply Done.singleton ord
    rw [← ord] at lo hi
    simp only [Bool.or_eq_true_iff,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with (a|a)|⟨a,checked⟩
    · exact certified_merge valid lo (m.route_merge.mp a)
    · obtain ⟨non,two⟩ := m.route_twohop.mp a
      exact certified_hop valid lo non two
    · exact certified_entropy valid lo (m.route_entropy.mp a).1 (normal valid hi checked)

end PaperTools.Net.Ray
