import USOsuperpolynomial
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
    (``USOsuperpolynomial.Paper.main_theorem, #[``USOsuperpolynomial.PaperPath.theorem2]),
    (``USOsuperpolynomial.PaperPath.theorem2, #[``USOsuperpolynomial.sink_query_omega_main]),
    (``USOsuperpolynomial.sink_query_omega_main, #[``USOsuperpolynomial.sink_query_main]),
    (``USOsuperpolynomial.sink_query_main,
      #[``USOsuperpolynomial.det_claim, ``USOsuperpolynomial.expect_comm,
        ``USOsuperpolynomial.exists_of_lt_expect]),
    (``USOsuperpolynomial.det_claim,
      #[``USOsuperpolynomial.degree_main, ``USOsuperpolynomial.markov, ``USOsuperpolynomial.le_sinkTime]),
    -- Theorem 3 from Proposition 7
    (``USOsuperpolynomial.PaperPath.theorem3, #[``USOsuperpolynomial.degree_main]),
    (``USOsuperpolynomial.degree_main,
      #[``USOsuperpolynomial.hard_levels, ``USOsuperpolynomial.cutoff_gt, ``USOsuperpolynomial.budget,
        ``USOsuperpolynomial.prob_final]),
    (``USOsuperpolynomial.hard_levels, #[``USOsuperpolynomial.base_hard, ``USOsuperpolynomial.amplify_samp]),
    (``USOsuperpolynomial.base_hard, #[``USOsuperpolynomial.base_count, ``USOsuperpolynomial.base_const]),
    -- Proposition 7 from Lemmas 12 and 13
    (``USOsuperpolynomial.amplify, #[``USOsuperpolynomial.amplify_claim]),
    (``USOsuperpolynomial.amplify_claim, #[``USOsuperpolynomial.amplify_samp]),
    (``USOsuperpolynomial.PaperPath.proposition7, #[``USOsuperpolynomial.amplify_samp]),
    (``USOsuperpolynomial.amplify_samp,
      #[``USOsuperpolynomial.Tree.route_short, ``USOsuperpolynomial.deep_query,
        ``USOsuperpolynomial.Tree.route_le, ``USOsuperpolynomial.sampT_valid, ``USOsuperpolynomial.samp_cfr,
        ``USOsuperpolynomial.two_mul_le_sq]),
    -- Lemma 12 from Lemma 11
    (``USOsuperpolynomial.route_short, #[``USOsuperpolynomial.Tree.route_short]),
    (``USOsuperpolynomial.route_tree, #[``USOsuperpolynomial.Tree.route_tree]),
    (``USOsuperpolynomial.Tree.route_short,
      #[``USOsuperpolynomial.Tree.route_tree, ``USOsuperpolynomial.Tree.routeNode_last,
        ``USOsuperpolynomial.Tree.node_far]),
    (``USOsuperpolynomial.Tree.route_tree, #[``USOsuperpolynomial.Tree.next_cert]),
    (``USOsuperpolynomial.Tree.next_cert, #[``USOsuperpolynomial.Tree.node_close]),
    -- Lemma 11
    (``USOsuperpolynomial.node_pair_far, #[``USOsuperpolynomial.Tree.node_far]),
    (``USOsuperpolynomial.node_pair_close, #[``USOsuperpolynomial.Tree.node_close]),
    (``USOsuperpolynomial.route_answer, #[``USOsuperpolynomial.Tree.route_answer]),
    (``USOsuperpolynomial.route_answer_node, #[``USOsuperpolynomial.Tree.route_answer_node]),
    (``USOsuperpolynomial.Tree.route_answer,
      #[``USOsuperpolynomial.Tree.out_eq_of_sameChoices, ``USOsuperpolynomial.Tree.routeNode_last]),
    (``USOsuperpolynomial.Tree.route_answer_node, #[``USOsuperpolynomial.Tree.out_eq_of_sameChoices]),
    (``USOsuperpolynomial.Tree.out_eq_of_sameChoices,
      #[``USOsuperpolynomial.Tree.node_close, ``USOsuperpolynomial.Tree.node_far]),
    (``USOsuperpolynomial.Tree.node_far,
      #[``USOsuperpolynomial.nodePair_far, ``USOsuperpolynomial.count_far]),
    (``USOsuperpolynomial.Tree.node_close,
      #[``USOsuperpolynomial.nodePair_close, ``USOsuperpolynomial.count_close]),
    -- Lemma 13
    (``USOsuperpolynomial.deep_queries, #[``USOsuperpolynomial.deep_query_exists]),
    (``USOsuperpolynomial.deep_query_exists,
      #[``USOsuperpolynomial.deep_query, ``USOsuperpolynomial.sampT_valid]),
    (``USOsuperpolynomial.deep_query, #[``USOsuperpolynomial.claim, ``USOsuperpolynomial.go_strategy]),
    (``USOsuperpolynomial.claim, #[``USOsuperpolynomial.claim_node]),
    (``USOsuperpolynomial.claim_node, #[``USOsuperpolynomial.node_step, ``USOsuperpolynomial.root_fail]),
    (``USOsuperpolynomial.root_fail, #[``USOsuperpolynomial.block_prob, ``USOsuperpolynomial.seqBlocks_support]),
    (``USOsuperpolynomial.block_prob,
      #[``USOsuperpolynomial.seqBlocks_marginal, ``USOsuperpolynomial.vertex_count,
        ``USOsuperpolynomial.subset_exp]),
    (``USOsuperpolynomial.vertex_count, #[``USOsuperpolynomial.sum_vertex_pow]),
    (``USOsuperpolynomial.subset_exp, #[``USOsuperpolynomial.subset_moment]),
    (``USOsuperpolynomial.node_step,
      #[``USOsuperpolynomial.nodeT_deep, ``USOsuperpolynomial.node_sim, ``USOsuperpolynomial.node_sum,
        ``USOsuperpolynomial.W_sum, ``USOsuperpolynomial.kappa_coord]),
    (``USOsuperpolynomial.node_sum, #[``USOsuperpolynomial.go_prefix, ``USOsuperpolynomial.node_good]),
    (``USOsuperpolynomial.node_sim, #[``USOsuperpolynomial.sim_trace]),
    (``USOsuperpolynomial.node_good, #[``USOsuperpolynomial.place_spec, ``USOsuperpolynomial.node_far]),
    (``USOsuperpolynomial.place_spec, #[``USOsuperpolynomial.place_faces_strong]),
    -- the constructed certified USOs are in the family
    (``USOsuperpolynomial.samp_cfr, #[``USOsuperpolynomial.sampT_cfr]),
    (``USOsuperpolynomial.sampT_cfr, #[``USOsuperpolynomial.nodePair_cfr]),
    (``USOsuperpolynomial.sampT_valid, #[``USOsuperpolynomial.node_hyp, ``USOsuperpolynomial.prod_support]),
    (``USOsuperpolynomial.construct_mem, #[``USOsuperpolynomial.Tree.pair_cfr]),
    (``USOsuperpolynomial.Tree.pair_cfr, #[``USOsuperpolynomial.nodePair_cfr]),
    (``USOsuperpolynomial.Inv.step, #[``USOsuperpolynomial.CFR.extend]),
    (``USOsuperpolynomial.extend_mem, #[``USOsuperpolynomial.CFR.extend]),
    -- Lemma 6 and Definition 4
    (``USOsuperpolynomial.place_faces, #[``USOsuperpolynomial.place_faces_strong]),
    (``USOsuperpolynomial.place_faces_strong, #[``USOsuperpolynomial.placed_single]),
    (``USOsuperpolynomial.placed_single, #[``USOsuperpolynomial.conflict_step]),
    (``USOsuperpolynomial.CFR.good,
      #[``USOsuperpolynomial.good_uniform, ``USOsuperpolynomial.good_replace])]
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
  let root ← getConstInfo ``USOsuperpolynomial.Paper.main_theorem
  let allowed : Array Name := #[`USOsuperpolynomial.Defs.Cube, `USOsuperpolynomial.Defs.Query,
    `USOsuperpolynomial.Defs.Probability]
  let mut pending := root.type.getUsedConstants
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index]!
      if owner.toString.startsWith "USOsuperpolynomial." then
        unless allowed.contains owner do
          throwError "Theorem 2 statement reaches {name} from extra module {owner}"
        let info ← getConstInfo name
        pending := pending ++ info.type.getUsedConstants
        if let some value := info.value? then
          pending := pending ++ value.getUsedConstants
  logInfo "Verified Theorem 2 statement dependencies: only the listed definition modules"
