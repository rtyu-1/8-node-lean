import K33e

/-! Audit the compiled proof terms. Run with `lake env lean Audit.lean`. -/

#check propext
#check Classical.choice
#check Quot.sound

#check K33e.c26
#check K33e.necessary_minor
#check K33e.Transcript.communication_cost
#check K33e.minor_monotonicity
#check K33e.minor_gain_at
#check K33e.minor_routingFactor
#check K33e.gamma_eq
#check K33e.minor_gamma

#check K33e.Recognition.finite_basis
#check K33e.Recognition.Program.time
#check K33e.Recognition.linear_time_of
#check K33e.Recognition.gain_iff_positive
#check K33e.Recognition.linear_time
#check K33e.Recognition.positive_time

/- Exercise the control flow with tiny machines. These are test doubles,
not implementations of either graph algorithm. -/
namespace RecognitionTests
open K33e.Recognition RAM

private def reply (b : Bool) : Machine := ⟨#[.stop b], 0, 1⟩
private def loop : Machine := ⟨#[.jump 0], 0, 1⟩
private def triangle : Input :=
  ⟨3, [(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2)]⟩
private def complete4 : Input :=
  ⟨4, triangle.arcs ++ [(0, 3), (1, 3), (2, 3), (3, 0), (3, 1), (3, 2)]⟩

-- Dense graphs skip both subroutines. At equality the width test must run.
example : Program.run ⟨1, loop, [loop]⟩ complete4 = (some true, 10) := by decide
example : Program.run ⟨1, reply false, [loop]⟩ triangle = (some true, 17) := by decide
example : Program.run ⟨1, reply true, [reply false, reply true, loop]⟩ triangle =
    (some true, 21) := by decide
example : Program.run ⟨1, reply true, [reply false]⟩ triangle = (some false, 20) := by decide
example : Program.run ⟨0, reply true, []⟩ ⟨0, []⟩ = (some false, 6) := by decide
example : Program.run ⟨1, loop, []⟩ triangle = (none, 20) := by decide
example : Program.run ⟨1, reply true, [loop]⟩ triangle = (none, 22) := by decide

end RecognitionTests

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let inputs := #[``K33e.Recognition.External.graphMinorTheorem,
    ``K33e.Recognition.External.planarWitness, ``K33e.Recognition.External.excludedPlanar,
    ``K33e.Recognition.External.widthTests, ``K33e.Recognition.External.minorTests]
  -- Include private declarations and the transcript proof in the PaperTools namespace.
  let mut decls : Array Name := #[]
  let mut outer : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `K33e.Recognition.External then
      outer := outer ++ data.constNames
    else if (`K33e).isPrefixOf mod then
      decls := decls ++ data.constNames
  for req in #[``K33e.necessary_minor, ``PaperTools.Transcript.by_entropy,
      ``K33e.Recognition.linear_time_of, ``K33e.Recognition.gain_iff_positive] do
    unless decls.contains req do
      throwError "missing core declaration {req}"
  let (_, allDeps) := ((decls.forM CollectAxioms.collect).run env).run {}
  for ax in allDeps.axioms do
    unless allowed.contains ax do
      throwError "unexpected core axiom {ax}"
  logInfo m!"Audited {decls.size} core declarations. Axioms: {allDeps.axioms}"
  let (_, outerDeps) := ((outer.forM CollectAxioms.collect).run env).run {}
  for ax in outerDeps.axioms do
    unless allowed.contains ax || inputs.contains ax do
      throwError "unapproved external axiom {ax}"
  logInfo m!"Audited {outer.size} declarations in Recognition.External."

  let converse := #[``K33e.network_iff, ``K33e.c26, ``K33e.necessary_minor,
    ``K33e.Transcript.communication_cost, ``K33e.Cost.geometric_routing]
  let monotonicity := #[``K33e.minor_gain_at, ``K33e.minor_monotonicity, ``K33e.minor_routingFactor,
    ``K33e.minor_gamma]
  for n in converse ++ monotonicity do
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    if monotonicity.contains n then
      for req in #[``K33e.Lift.minor_plan, ``K33e.Lift.Plan.block,
          ``K33e.Lift.metric_gap_of_nonneg, ``K33e.Lift.no_routes] do
        unless deps.visited.contains req do
          throwError "{n} does not use {req}"
      for forbidden in #[``K33e.c26, ``K33e.network_iff, ``K33e.twoConnected_price] do
        if deps.visited.contains forbidden then
          throwError "{n} depends on the forbidden-minor converse {forbidden}"
    else
      for req in #[``PaperTools.Transcript.by_entropy, ``K33e.Transcript.records_on_set,
          ``K33e.Transcript.weighted_transcript, ``K33e.Transcript.information_cost] do
        unless deps.visited.contains req do
          throwError "{n} does not use {req}"
    logInfo m!"Checked {n}. Axioms: {deps.axioms}"

  for n in #[``K33e.Recognition.finite_basis, ``K33e.Recognition.linear_time,
      ``K33e.Recognition.positive_time] do
    unless outer.contains n do
      throwError "missing recognition theorem {n}"
    let (_, deps) := ((CollectAxioms.collect n).run env).run {}
    for ax in inputs do
      let needed := n != ``K33e.Recognition.finite_basis ||
        ax == ``K33e.Recognition.External.graphMinorTheorem
      unless deps.axioms.contains ax == needed do
        throwError "unexpected dependency status for {ax} in {n}"
    for req in #[``K33e.minor_monotonicity, ``K33e.Recognition.finite_basis_of] do
      unless deps.visited.contains req do
        throwError "{n} does not use {req}"
    if n != ``K33e.Recognition.finite_basis then
      for req in #[``K33e.Recognition.cutoff_of, ``K33e.Recognition.Narrow.edge_bound,
          ``K33e.Recognition.compile, ``K33e.Recognition.correct, ``K33e.Recognition.Program.time,
          ``K33e.Recognition.overflow_spec, ``K33e.Recognition.RAM.execute_bound] do
        unless deps.visited.contains req do
          throwError "{n} does not use {req}"
    if n == ``K33e.Recognition.positive_time then
      for req in #[``K33e.Recognition.gain_iff_positive, ``K33e.Capacity.scale,
          ``K33e.Capacity.parallel, ``K33e.Capacity.direct, ``K33e.Lift.no_routes] do
        unless deps.visited.contains req do
          throwError "{n} does not use {req}"
    logInfo m!"Checked {n}. Axioms: {deps.axioms}"
