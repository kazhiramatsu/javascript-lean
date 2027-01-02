import FlowEvalGlobalInstall

/-!
Save the value of the instantiated declaration to initial before
an optional var initializer. Transfer the saved value through the
following empty completion. The cuts make the two writes individually
available to callers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalGlobalComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store globals readGlobal
  readGlobal_eq)
variable {s t u w z : State} {caller strict direct : Bool} {x : String} {v : V}
open EvalGlobal (Scenario Claim Prior Attributes)
variable {p : Scenario} {program : EvalGlobal.Code} {claim : Claim}


def emit : EvalTransfer.Compiler EvalGlobal.Code State := fun direct strict program =>
  (decision direct strict program).bind fun gate => require (gate = .ready .global) <|
    (instantiate program).bind fun _ =>
      (readGlobal program.name).bind fun initial =>
        (write "initial" initial).bind fun _ =>
          (initializer program).bind fun _ =>
            .read fun w => require (w.globals.own (key "initial") =
              some (.data initial true true false)) (.done (.normal initial))

theorem modeled : EvalTransfer.Models EvalGlobal.engine emit := by
  intro direct strict program s
  change effect _ _ = EvalGlobal.evaluate direct strict program s
  rw [emit,sequence,decision_eq,EvalGlobal.evaluate]
  dsimp only [Option.bind,Bind.bind]
  rw [require_eq]
  apply continue_eq
  intro _
  rw [resume,instantiate_eq]
  apply continue_eq
  intro t
  rw [sequence,readGlobal_eq]
  cases AnnexEval.own t.globals program.name with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    rw [resume,write_eq]
    apply continue_eq
    intro u
    rw [resume,initializer_eq]
    apply continue_eq
    intro w
    rw [effect,require_eq];rfl

theorem emit_iff {completion} :
    Trace (emit direct strict program) s completion w ↔
      ∃ v t u, completion = .normal v ∧
        EvalGlobal.Evaluated direct strict program s v t u w := by
  rw [Trace,trace_iff,modeled]
  exact EvalGlobal.evaluate_iff

theorem cuts (ran : Trace (emit direct strict program) s (.normal v) w) :
    ∃ t u, Trace (decision direct strict program) s (.ready .global) s ∧
      Trace (instantiate program) s () t ∧ Trace (readGlobal program.name) t v t ∧
      Trace (write "initial" v) t () u ∧ Trace (initializer program) u () w ∧
      w.globals.own (key "initial") = some (.data v true true false) := by
  obtain ⟨_,t,u,eq,history⟩ := emit_iff.mp ran
  cases eq
  refine ⟨t,u,?_,instantiate_iff.mpr history.installed,?_,write_iff.mpr history.stored,
    store_trace.mpr ((initializer_eq ..).trans history.initialized),history.finalSlot⟩
  · rw [Trace,trace_iff,decision_eq,history.approved]
  · rw [Trace,trace_iff,readGlobal_eq,history.loaded];rfl

theorem before_initializer {init d}
    (ran : Trace (emit direct strict (.binding init)) s (.normal v) w)
    (prior : s.globals.own (key "x") = some (.data d true true false)) :
    v = d ∧ Trace (instantiate (.binding init)) s () s := by
  obtain ⟨_,t,u,eq,history⟩ := emit_iff.mp ran
  cases eq
  exact ⟨(history.before_initializer prior).1,prior_var prior init⟩

end JsProof.Test262.EvalGlobalComposition
