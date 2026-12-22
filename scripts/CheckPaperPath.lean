import SuperpolyUSO
import Lean.Util.FoldConsts

/-!
Run with `lake env lean scripts/CheckPaperPath.lean`.

(a) Check that the constants named in the documented proof structure are
actually used in the proof terms, not just mentioned in docstrings. These checks
describe the high-level composition; they do not assert that every low-level
step is identical to the prose proof.

(b) Starting from the *type* of the headline theorem, follow all project
constants reachable from it and fail if any lives outside the allowed `Defs/`
modules, so the stated reading surface cannot grow unnoticed.
-/

open Lean Elab Command in
run_cmd do
  let checks : Array (Name × Array Name) := #[
    -- Theorem 2 from Theorem 3
    (``SuperpolyUSO.Paper.main_theorem, #[``SuperpolyUSO.PaperPath.theorem2]),
    (``SuperpolyUSO.PaperPath.theorem2, #[``SuperpolyUSO.sink_query_omega_main]),
    (``SuperpolyUSO.sink_query_omega_main, #[``SuperpolyUSO.sink_query_main]),
    (``SuperpolyUSO.sink_query_main,
      #[``SuperpolyUSO.det_claim, ``SuperpolyUSO.expect_comm,
        ``SuperpolyUSO.exists_of_lt_expect]),
    (``SuperpolyUSO.det_claim,
      #[``SuperpolyUSO.degree_main, ``SuperpolyUSO.markov, ``SuperpolyUSO.le_sinkTime]),
    -- Theorem 3 from Proposition 7
    (``SuperpolyUSO.PaperPath.theorem3, #[``SuperpolyUSO.degree_main]),
    (``SuperpolyUSO.degree_main,
      #[``SuperpolyUSO.hard_levels, ``SuperpolyUSO.cutoff_gt, ``SuperpolyUSO.budget,
        ``SuperpolyUSO.prob_final]),
    (``SuperpolyUSO.hard_levels, #[``SuperpolyUSO.base_hard, ``SuperpolyUSO.amplify_samp]),
    (``SuperpolyUSO.base_hard, #[``SuperpolyUSO.base_count, ``SuperpolyUSO.base_const]),
    -- Proposition 7 from Lemmas 12 and 13
    (``SuperpolyUSO.amplify, #[``SuperpolyUSO.amplify_claim]),
    (``SuperpolyUSO.amplify_claim, #[``SuperpolyUSO.amplify_samp]),
    (``SuperpolyUSO.PaperPath.proposition7, #[``SuperpolyUSO.amplify_samp]),
    (``SuperpolyUSO.amplify_samp,
      #[``SuperpolyUSO.Tree.route_short, ``SuperpolyUSO.deep_query,
        ``SuperpolyUSO.Tree.route_le, ``SuperpolyUSO.sampT_valid, ``SuperpolyUSO.samp_cfr,
        ``SuperpolyUSO.two_mul_le_sq]),
    -- Lemma 12 from Lemma 11
    (``SuperpolyUSO.route_short, #[``SuperpolyUSO.Tree.route_short]),
    (``SuperpolyUSO.route_tree, #[``SuperpolyUSO.Tree.route_tree]),
    (``SuperpolyUSO.Tree.route_short,
      #[``SuperpolyUSO.Tree.route_tree, ``SuperpolyUSO.Tree.routeNode_last,
        ``SuperpolyUSO.Tree.node_far]),
    (``SuperpolyUSO.Tree.route_tree, #[``SuperpolyUSO.Tree.next_cert]),
    (``SuperpolyUSO.Tree.next_cert, #[``SuperpolyUSO.Tree.node_close]),
    -- Lemma 11
    (``SuperpolyUSO.node_pair_far, #[``SuperpolyUSO.Tree.node_far]),
    (``SuperpolyUSO.node_pair_close, #[``SuperpolyUSO.Tree.node_close]),
    (``SuperpolyUSO.route_answer, #[``SuperpolyUSO.Tree.route_answer]),
    (``SuperpolyUSO.route_answer_node, #[``SuperpolyUSO.Tree.route_answer_node]),
    (``SuperpolyUSO.Tree.route_answer,
      #[``SuperpolyUSO.Tree.out_eq_of_sameChoices, ``SuperpolyUSO.Tree.routeNode_last]),
    (``SuperpolyUSO.Tree.route_answer_node, #[``SuperpolyUSO.Tree.out_eq_of_sameChoices]),
    (``SuperpolyUSO.Tree.out_eq_of_sameChoices,
      #[``SuperpolyUSO.Tree.node_close, ``SuperpolyUSO.Tree.node_far]),
    (``SuperpolyUSO.Tree.node_far,
      #[``SuperpolyUSO.nodePair_far, ``SuperpolyUSO.count_far]),
    (``SuperpolyUSO.Tree.node_close,
      #[``SuperpolyUSO.nodePair_close, ``SuperpolyUSO.count_close]),
    -- Lemma 13
    (``SuperpolyUSO.deep_queries, #[``SuperpolyUSO.deep_query_exists]),
    (``SuperpolyUSO.deep_query_exists,
      #[``SuperpolyUSO.deep_query, ``SuperpolyUSO.sampT_valid]),
    (``SuperpolyUSO.deep_query, #[``SuperpolyUSO.claim, ``SuperpolyUSO.go_strategy]),
    (``SuperpolyUSO.claim, #[``SuperpolyUSO.claim_node]),
    (``SuperpolyUSO.claim_node, #[``SuperpolyUSO.node_step, ``SuperpolyUSO.root_fail]),
    (``SuperpolyUSO.root_fail, #[``SuperpolyUSO.block_prob, ``SuperpolyUSO.seqBlocks_support]),
    (``SuperpolyUSO.block_prob,
      #[``SuperpolyUSO.seqBlocks_marginal, ``SuperpolyUSO.vertex_count,
        ``SuperpolyUSO.subset_exp]),
    (``SuperpolyUSO.vertex_count, #[``SuperpolyUSO.sum_vertex_pow]),
    (``SuperpolyUSO.subset_exp, #[``SuperpolyUSO.subset_moment]),
    (``SuperpolyUSO.node_step,
      #[``SuperpolyUSO.nodeT_deep, ``SuperpolyUSO.node_sim, ``SuperpolyUSO.node_sum,
        ``SuperpolyUSO.W_sum, ``SuperpolyUSO.kappa_coord]),
    (``SuperpolyUSO.node_sum, #[``SuperpolyUSO.go_prefix, ``SuperpolyUSO.node_good]),
    (``SuperpolyUSO.node_sim, #[``SuperpolyUSO.sim_trace]),
    (``SuperpolyUSO.node_good, #[``SuperpolyUSO.place_spec, ``SuperpolyUSO.node_far]),
    (``SuperpolyUSO.place_spec, #[``SuperpolyUSO.place_faces_strong]),
    -- the constructed certified USOs are in the family
    (``SuperpolyUSO.samp_cfr, #[``SuperpolyUSO.sampT_cfr]),
    (``SuperpolyUSO.sampT_cfr, #[``SuperpolyUSO.nodePair_cfr]),
    (``SuperpolyUSO.sampT_valid, #[``SuperpolyUSO.node_hyp, ``SuperpolyUSO.prod_support]),
    (``SuperpolyUSO.construct_mem, #[``SuperpolyUSO.Tree.pair_cfr]),
    (``SuperpolyUSO.Tree.pair_cfr, #[``SuperpolyUSO.nodePair_cfr]),
    (``SuperpolyUSO.Inv.step, #[``SuperpolyUSO.CFR.extend]),
    (``SuperpolyUSO.extend_mem, #[``SuperpolyUSO.CFR.extend]),
    -- Lemma 6 and Definition 4
    (``SuperpolyUSO.place_faces, #[``SuperpolyUSO.place_faces_strong]),
    (``SuperpolyUSO.place_faces_strong, #[``SuperpolyUSO.placed_single]),
    (``SuperpolyUSO.placed_single, #[``SuperpolyUSO.conflict_step]),
    (``SuperpolyUSO.CFR.good,
      #[``SuperpolyUSO.good_uniform, ``SuperpolyUSO.good_replace])]
  for (decl, required) in checks do
    let info ← getConstInfo decl
    let some proof := info.value? (allowOpaque := true) | throwError "No proof body for {decl}"
    -- Proofs by recursion are compiled into auxiliary constants named below `decl`
    -- (e.g. `decl._proof_1`); follow those, and only those.
    let mut used : Array Name := #[]
    let mut todo := proof.getUsedConstants
    let mut visited : NameSet := {}
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if visited.contains name then continue
      visited := visited.insert name
      used := used.push name
      if decl.isPrefixOf name && name != decl then
        if let some v := (← getConstInfo name).value? (allowOpaque := true) then
          todo := todo ++ v.getUsedConstants
    for dependency in required do
      unless used.contains dependency do
        throwError "{decl} does not use required paper step {dependency}"
    logInfo m!"Verified paper steps in {decl}"
  -- Follow project definitions reachable from the theorem TYPE, not its proof.
  let env ← getEnv
  let root ← getConstInfo ``SuperpolyUSO.Paper.main_theorem
  let allowed : Array Name := #[`SuperpolyUSO.Defs.Cube, `SuperpolyUSO.Defs.Query,
    `SuperpolyUSO.Defs.Probability]
  let mut pending := root.type.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index]!
      if owner.toString.startsWith "SuperpolyUSO." then
        unless allowed.contains owner do
          throwError "Theorem 2 statement reaches {name} from extra module {owner}"
        let info ← getConstInfo name
        pending := pending ++ info.type.getUsedConstants
        if let some value := info.value? then
          pending := pending ++ value.getUsedConstants
  logInfo "Verified Theorem 2 statement dependencies: only the listed definition modules"
