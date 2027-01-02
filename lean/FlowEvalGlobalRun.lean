import FlowEvalGlobalVerify

/-!
One source plan returns the saved value and the post-helper state.
Its intermediate states carry the preparation, installation, initial
assignment and optional initializer in that order.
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


def finalChecks (p : Scenario) (v : V) : Code State Unit :=
  (verify p.claim).bind fun _ =>
    .read fun z => require (z.globals.own (key "initial") = some (.data v true true false))
      (checks v p.claim)

theorem final_iff : Trace (finalChecks p v) w () z ↔
    EvalGlobal.Validated w p.claim z ∧
    z.globals.own (key "initial") = some (.data v true true false) ∧ EvalGlobal.Checks z v p.claim := by
  rw [finalChecks,then_iff]
  constructor
  · rintro ⟨u,op,last⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,require_iff,← Flow.VM.execution_iff] at last
    obtain ⟨same,tests⟩ := last
    obtain ⟨ok,rfl⟩ := checks_iff.mp tests
    exact ⟨verify_iff.mp op,same,ok⟩
  · rintro ⟨op,same,ok⟩
    refine ⟨_,verify_iff.mpr op,?_⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,require_iff,← Flow.VM.execution_iff]
    exact ⟨same,checks_iff.mpr ⟨ok,rfl⟩⟩

def run (caller : Bool) (p : Scenario) : Code State V :=
  (setup p).bind fun _ =>
    (emit p.call.direct (p.strict caller) p.code).bind fun
      | .normal v => (finalChecks p v).bind fun _ => .done v
      | _ => .blocked "missing normal eval completion"

theorem run_iff :
    Trace (run caller p) {} v z ↔ ∃ s t u w, EvalGlobal.Witness caller p s t u w z v := by
  rw [run,then_iff]
  constructor
  · rintro ⟨s,setup,body⟩
    obtain ⟨c,w,ran,rest⟩ := bind_iff.mp body
    obtain ⟨value,t,u,rfl,eval⟩ := emit_iff.mp ran
    obtain ⟨last,post,done⟩ := then_iff.mp rest
    obtain ⟨rfl,rfl⟩ := done_iff.mp done
    obtain ⟨validate,identity,checks⟩ := final_iff.mp post
    exact ⟨_,_,_,_,setup_iff.mp setup,eval,validate,identity,checks⟩
  · rintro ⟨s,t,u,w,history⟩
    exact ⟨_,setup_iff.mpr history.ready,bind_iff.mpr
      ⟨_,_,emit_iff.mpr ⟨_,_,_,rfl,history.applied⟩,then_iff.mpr
        ⟨_,final_iff.mpr ⟨history.checked,history.identity,history.assertions⟩,
        done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

theorem complete :
    EvalGlobal.run caller p = some z ↔ ∃ v, Trace (run caller p) {} v z := by
  rw [EvalGlobal.run_iff]
  constructor
  · rintro ⟨s,t,u,w,v,history⟩;exact ⟨_,run_iff.mpr ⟨_,_,_,_,history⟩⟩
  · rintro ⟨v,hit⟩
    obtain ⟨s,t,u,w,history⟩ := run_iff.mp hit
    exact ⟨_,_,_,_,_,history⟩

theorem saved_callable {b} (hit : Trace (run caller p) {} v z)
    (chosen : p.code.selected = some b) :
    Trace (readGlobal "initial") z v z ∧ Trace (AnnexEvalComposition.invoke v) z b.value z := by
  obtain ⟨s,t,u,w,history⟩ := run_iff.mp hit
  obtain ⟨_,seen,called⟩ := history.saved_callable chosen
  rw [Trace,Trace,trace_iff,trace_iff,readGlobal_eq,seen,AnnexEvalComposition.invoke_eq,called]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.EvalGlobalComposition
