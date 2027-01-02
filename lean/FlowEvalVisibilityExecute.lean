import FlowEvalVisibilitySetup

/-!
Create the selected environment, resolve its declaration and perform
any initializer before probing the binding again. The final completion
is the directive string for strict directives and empty otherwise.
The branch for an indirect non-strict call preserves all local records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalVisibilityComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Values (Text)
open Objects.Compound
open EvalCells (Store Scope Heap localId localFrame evalId top root context inside nested enter
  outer destination owner sameHeap)
open EvalPreflight (Destination)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store)
open EvalCellsComposition (reserve reserve_eq declare declare_eq publish publish_eq
  readValue readValue_eq absent absent_eq gate gate_eq instantiate instantiate_eq writeVar
  writeVar_eq compareValue compareValue_eq claim claim_eq)
open EvalVisibility (Scenario Body Test)
variable {s t u z : Store} {caller strict direct : Bool} {x : String} {v : V}
  {h : Heap} {chain : Scope} {r : Env.Record} {p : Scenario} {b : Body} {test : Test}


open EvalVisibility (complete)

def emit (test : Test) : EvalTransfer.Compiler Body Store := fun direct strict b =>
  let d := destination test.localCall direct strict
  let chain := enter direct test.scope
  (gate test.localCall direct strict b.name b.code.function).bind fun verdict =>
    require (verdict = .ready d) <|
      (instantiate d b.name b.code.function).bind fun _ => .read fun t =>
       (isolate t.heap (claim (context b.name strict) chain (owner d))).bind fun resolved =>
        insist (sameHeap resolved.2 t.heap) <|
          (assign b d).bind fun _ =>
           (readValue chain (owner d) b.name).bind fun v =>
            (reflects b.code v).bind fun visible =>
              insist visible (.done (complete b))

theorem emit_eq (test : Test) (direct strict : Bool) (b : Body) (s : Store) :
    effect (emit test direct strict b) s = EvalVisibility.evaluate test direct strict b s := by
  have single {A B : Type} (a : A) (k : A → Option B) : (some a >>= k) = k a := rfl
  unfold emit EvalVisibility.evaluate
  dsimp only
  rw [sequence,gate_eq,single,require_eq]
  apply continue_eq;intro _
  rw [resume,instantiate_eq]
  apply continue_eq;intro t
  rw [effect,sequence,isolate_eq,store_effect,claim_eq]
  cases WithEval.claim (context b.name strict) (enter direct test.scope)
      (owner (destination test.localCall direct strict)) t.heap with
  | none => rfl
  | some h =>
    rw [single]
    dsimp only [Option.map]
    rw [single,Flow.Linear.test]
    apply continue_eq;intro _
    rw [resume,assign_eq]
    apply continue_eq;intro u
    rw [sequence,readValue_eq]
    cases EvalCells.readValue u (enter direct test.scope)
        (owner (destination test.localCall direct strict)) b.name with
    | none => rfl
    | some v =>
      dsimp only [Option.map]
      rw [single,single,sequence,reflects_eq,single,Flow.Linear.test]
      apply continue_eq;intro _;rfl

theorem modeled (test : Test) : EvalTransfer.Models (EvalVisibility.engine test) (emit test) :=
  emit_eq test

theorem emit_iff {result} :
    Trace (emit test direct strict b) s result u ↔
      result = complete b ∧ ∃ t v, EvalVisibility.Evaluated test direct strict b s t u v := by
  rw [Trace,trace_iff,emit_eq,EvalVisibility.evaluate_iff]

theorem entered {result} (run : Trace (emit test direct strict b) s result u) :
    let d := destination test.localCall direct strict
    let chain := enter direct test.scope
    ∃ t v, Trace (instantiate d b.name b.code.function) s () t ∧
      Trace (claim (context b.name strict) chain (owner d)) t.heap () t.heap ∧
      Trace (assign b d) t () u ∧ Trace (readValue chain (owner d) b.name) u v u ∧
      Trace (reflects b.code v) u true u ∧ result = complete b := by
  obtain ⟨eq,t,v,ok⟩ := emit_iff.mp run
  refine ⟨t,v,store_trace.mpr ((instantiate_eq ..).trans ok.installed),
    EvalCellsComposition.claim_iff.mpr ok.resolved,
    store_trace.mpr ((assign_eq ..).trans ok.wrote),
    EvalCellsComposition.readValue_iff.mpr ⟨ok.cell,rfl⟩,trace_iff.mpr ?_,eq⟩
  rw [reflects_eq,ok.visible]

theorem private_frame {result} (hit : Trace (emit test direct true b) s result u) :
    u.script.globals = s.script.globals ∧
    ∀ i name, i ≠ evalId → EvalCells.fetch ⟨i,name⟩ u.memory = EvalCells.fetch ⟨i,name⟩ s.memory := by
  obtain ⟨_,_,_,w⟩ := emit_iff.mp hit
  exact w.private_frame

theorem indirect_frame {result} (hit : Trace (emit test false false b) s result u) :
    u.memory = s.memory := by
  obtain ⟨_,_,_,w⟩ := emit_iff.mp hit
  exact w.indirect_frame

end JsProof.Test262.EvalVisibilityComposition
