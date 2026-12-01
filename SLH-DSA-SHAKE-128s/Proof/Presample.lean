import «SLH-DSA-SHAKE-128s».Proof.CacheReplay
import VCVio.OracleComp.QueryTracking.RandomOracle.DeferredSampling
import VCVio.OracleComp.QueryTracking.RandomOracle.Presampling
import «SLH-DSA-SHAKE-128s».Proof.GraphFreshSampling
import «SLH-DSA-SHAKE-128s».Proof.CanonicalGraph.Programming
import «SLH-DSA-SHAKE-128s».Proof.GrowthBudget

/-!
# Prepending the honest warmup is free

Every charge is parameterised by the honest cells, but the experiment samples the seeds — and
so determines the cells — inside the run. Closing that needs the experiment rewritten as
*sample a cell table, then program the oracle from it*, which is what
`CanonicalGraph.Programming` does for key generation.

The step that lets such a rewrite be prepended to a run at all is VCVio's
`OracleComp.RandomOraclePresampling.evalDist_prepend_prefix`: under the lazy random oracle,
running any total prefix before a fixed computation and discarding the prefix's result does not
change the law of the computation's value. `evalDist_prepend_prefix_world` is that statement in
the game's oracle world. Note the `Prod.fst`: the two runs end with *different caches*, since
the prefix fills entries, so only the value can be compared. That is all any later step needs.
-/

open OracleComp OracleSpec

namespace SlhDsaSecurity.Presample

/-- **Any prefix may be prepended to a run of the game's world** and its result discarded,
without changing the law of the run's value. -/
theorem evalDist_prepend_prefix_world {α β : Type}
    (before : OracleComp OracleWorld β) (computation : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    Prod.fst <$> (simulateQ KeygenUniform.rom computation).run cache =ᵈ
      (Prod.fst <$> (simulateQ KeygenUniform.rom
        (before >>= fun _ => computation)).run cache) := by
  simpa only [KeygenUniform.rom, Xmss.RandomOracleModel.impl, unifFwdImpl] using
    OracleComp.RandomOraclePresampling.evalDist_prepend_prefix
      (QueryImpl.ofLift unifSpec ProbComp) before computation cache

/-! ## The honest traversal, in the game's world

The honest parties' queries form an adaptive traversal: each node's byte input is built from
its children's cells, so it depends on answers given earlier. `worldEvaluate` is that traversal
in the experiment's own monad. -/

/-- The graph traversal, in the experiment's oracle world. -/
noncomputable def worldEvaluate {State Index : Type} (input : Index → State → Bytes)
    (step : Index → State → HashOutput → State) :
    List Index → State → OracleComp OracleWorld State
  | [], state => pure state
  | node :: nodes, state => do
      let output ← (query (spec := OracleWorld) (Sum.inr (input node state)) :
        OracleComp OracleWorld HashOutput)
      worldEvaluate input step nodes (step node state output)

/-! ## Prepending the warmup

The traversal the experiment's honest parties perform is
`CanonicalGraph.Programming.warmup`, whose coordinates are the structural nodes in rank order.
It may be prepended to any computation of the game's world for free — which is what fixes the
honest cells before the adversary runs, since
`GraphFreshSampling.evalDist_evaluate_eq_uniform_program` then turns that traversal into a
uniform table and a programmed cache. -/

/-- The warmup traversal, in the experiment's oracle world. -/
noncomputable def worldWarmup (publicSeed secretSeed : Digest) :
    OracleComp OracleWorld CanonicalGraph.Cells :=
  worldEvaluate (CanonicalGraph.Programming.input publicSeed)
    CanonicalGraph.Programming.assign CanonicalGraph.Programming.order
    (CanonicalGraph.Programming.initialCells secretSeed)

/-- **The warmup may be prepended to any run from the empty cache.** -/
theorem evalDist_prepend_warmup {α : Type} (computation : OracleComp OracleWorld α)
    (publicSeed secretSeed : Digest) :
    Prod.fst <$> (simulateQ KeygenUniform.rom computation).run ∅ =ᵈ
      (Prod.fst <$> (simulateQ KeygenUniform.rom
        (worldWarmup publicSeed secretSeed >>= fun _ => computation)).run ∅) :=
  evalDist_prepend_prefix_world (worldWarmup publicSeed secretSeed) computation ∅

/-! ## Inserting the warmup after the seeds

The experiment does not begin with hash calls: it begins by sampling the three seeds, which
are coin queries. The warmup can only be written down once those seeds exist, so it has to be
inserted *after* them rather than prepended to the whole run.

That is sound because coin queries leave the hash cache alone (`run_liftM_probComp`), and the
warmup law `evalDist_prepend_warmup` applies at each fixed value of the seeds. -/

/-- Simulating a purely-sampling computation leaves the hash cache untouched: `rom` is
`unifFwdImpl + randomOracle`, and the left component never writes to the cache. -/
theorem run_liftM_probComp {γ : Type} (sample : ProbComp γ) (cache : QueryCache HashSpec) :
    (simulateQ KeygenUniform.rom (liftM sample : OracleComp OracleWorld γ)).run cache =
      (fun value => (value, cache)) <$> sample :=
  roSim.run_liftM (randomOracle :
    QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) sample cache

/-- **The warmup may be inserted after the seeds are sampled.** -/
theorem evalDist_prepend_warmup_after {α γ : Type} (sample : ProbComp γ)
    (rest : γ → OracleComp OracleWorld α) (publicSeed secretSeed : γ → Digest) :
    Prod.fst <$> (simulateQ KeygenUniform.rom
        ((liftM sample : OracleComp OracleWorld γ) >>= rest)).run ∅ =ᵈ
      (Prod.fst <$> (simulateQ KeygenUniform.rom
        ((liftM sample : OracleComp OracleWorld γ) >>= fun value =>
          worldWarmup (publicSeed value) (secretSeed value) >>= fun _ => rest value)).run ∅) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, run_liftM_probComp, bind_map_left]
  refine EvalDistEq.bind_right _ (fun value => ?_)
  simpa only [simulateQ_bind, StateT.run_bind, map_bind] using
    evalDist_prepend_warmup (rest value) (publicSeed value) (secretSeed value)

/-! ## The world traversal is the lifted one

`worldEvaluate` is written in the experiment's monad so that it can be prepended to the
experiment. It is the same computation as `GraphFreshSampling.evaluate`, lifted — each step's query
is the hash query routed through the sum — and `rom` simulates a right-lifted computation
through `randomOracle` alone.

So everything already proved about the warmup in the hash-only world transfers: in particular
`CanonicalGraph.Programming.warmup_uniform`, which gives the traversal's exact law as a uniform
table and a programmed cache. That is what turns the prepended warmup into *fixed cells*. -/

theorem worldEvaluate_eq_liftM {State Index : Type} (input : Index → State → Bytes)
    (step : Index → State → HashOutput → State) (nodes : List Index) (state : State) :
    worldEvaluate input step nodes state =
      liftM (GraphFreshSampling.evaluate input step nodes state) := by
  induction nodes generalizing state with
  | nil => rfl
  | cons node rest ih =>
    rw [worldEvaluate, GraphFreshSampling.evaluate, liftM_bind]
    exact congrArg (Bind.bind _) (funext fun output => ih (step node state output))

/-- The warmup's run in the game's world is its run in the hash-only world. -/
theorem run_worldWarmup (publicSeed secretSeed : Digest) (cache : QueryCache HashSpec) :
    (simulateQ KeygenUniform.rom (worldWarmup publicSeed secretSeed)).run cache =
      (simulateQ randomOracle
        (CanonicalGraph.Programming.warmup publicSeed secretSeed)).run cache := by
  rw [worldWarmup, worldEvaluate_eq_liftM,
    show KeygenUniform.rom = unifFwdImpl HashSpec + (randomOracle :
      QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) from rfl,
    QueryImpl.simulateQ_add_liftM_right]
  rfl

/-! ## The warmup must sit outside the counting

A trap worth naming, because taking the obvious route would quietly break the budget. The
warmup queries every structural node — around `2 ^ 26` of them — so inserting it *inside*
`Security.countAllHashes` would charge all of those to `q`. The analysis needs the warmup; the
accounting must not see it.

So the warmup goes outside the counted computation. That in turn means the seeds, which the
warmup needs, must be sampled outside it too — and they can be, because they are coin queries
and `Security.hashCost` charges nothing for a coin. `countAllHashes_liftM_probComp` is that
fact, and with `GrowthBudget.countAllHashes_bind` it lets the seed sampling be pulled out of
the counter without changing a single count. -/

/-- Counting a purely-sampling computation charges nothing. -/
theorem countAllHashes_liftM_probComp {γ : Type} (sample : ProbComp γ) :
    Security.countAllHashes (liftM sample : OracleComp OracleWorld γ) =
      (fun value => (value, 0)) <$> (liftM sample : OracleComp OracleWorld γ) := by
  induction sample using OracleComp.inductionOn with
  | pure value => simp [GrowthBudget.countAllHashes_pure]
  | query_bind coin next ih =>
    have hlift : (liftM (liftM (OracleSpec.query coin) >>= next) :
        OracleComp OracleWorld _) =
        liftM (OracleWorld.query (Sum.inl coin)) >>= fun answer =>
          (liftM (next answer) : OracleComp OracleWorld _) := by
      rw [liftM_bind]
      rfl
    rw [hlift, GrowthBudget.countAllHashes_query_bind]
    simp only [ih, Security.hashCost, Xmss.RandomOracleModel.hashCost,
      map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Nat.zero_add]

/-- The counter passes through a purely-sampling prefix untouched. -/
theorem countAllHashes_liftM_bind {α γ : Type} (sample : ProbComp γ)
    (rest : γ → OracleComp OracleWorld α) :
    Security.countAllHashes ((liftM sample : OracleComp OracleWorld γ) >>= rest) =
      (liftM sample : OracleComp OracleWorld γ) >>= fun value =>
        Security.countAllHashes (rest value) := by
  rw [GrowthBudget.countAllHashes_bind, countAllHashes_liftM_probComp]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind, Nat.zero_add]
  exact congrArg (Bind.bind _) (funext fun value => by simp)

/-- **The experiment, warmed.** Inserting the warmup after the seeds leaves the law of the
counted run's value unchanged — the warmup is outside the counter, so it costs nothing, and
the seeds are coin queries, so pulling them out of the counter costs nothing either. -/
theorem evalDist_counted_warmed {α γ : Type} (sample : ProbComp γ)
    (rest : γ → OracleComp OracleWorld α) (publicSeed secretSeed : γ → Digest) :
    Prod.fst <$> (simulateQ KeygenUniform.rom
        (Security.countAllHashes ((liftM sample : OracleComp OracleWorld γ) >>= rest))).run ∅ =ᵈ
      (Prod.fst <$> (simulateQ KeygenUniform.rom
        ((liftM sample : OracleComp OracleWorld γ) >>= fun value =>
          worldWarmup (publicSeed value) (secretSeed value) >>= fun _ =>
            Security.countAllHashes (rest value))).run ∅) := by
  rw [countAllHashes_liftM_bind]
  exact evalDist_prepend_warmup_after sample
    (fun value => Security.countAllHashes (rest value)) publicSeed secretSeed

end SlhDsaSecurity.Presample
