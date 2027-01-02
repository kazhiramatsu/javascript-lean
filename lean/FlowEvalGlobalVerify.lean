import FlowEvalGlobalProbe
import Test262EvalGlobalEffects

/-!
Invoke the actual saved function after the descriptor probe. A
duplicate declaration also reads the current f and compares its
identity with the saved one before making the second call.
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


open AnnexEvalComposition (invoke invoke_eq evaluate evaluate_eq)

def expect (op : Code State V) (expected : V) : Code State Unit :=
  op.bind fun v => require (v = expected) (.done ())

theorem expect_iff {op : Code State V} {result : Option V}
    (eq : effect op s = result.map fun a => (a,s)) :
    Trace (expect op v) s () t ↔ result = some v ∧ s = t := by
  rw [expect,Trace,store_trace,store_bind,eq]
  cases result with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | some actual =>
    dsimp only [Option.map,Option.bind,Bind.bind]
    rw [require]
    by_cases ok : actual = v
    · rw [ite_eq_left ok,Option.some.injEq,and_iff_right ok]
      exact (Option.some.injEq _ _).to_iff
    · rw [ite_eq_right ok,Option.some.injEq]
      exact ⟨(fun bad => nomatch bad),fun bad => False.elim (ok bad.1)⟩

def checks (v : V) : Claim → Code State Unit
  | .binding _ initial _ => require (v = EvalGlobal.scalar initial) (.done ())
  | .single n _ =>
    (expect (evaluate v .functionType) (str "function")).bind fun _ =>
      expect (invoke v) (num n)
  | .duplicate a b =>
    (expect (invoke v) (.primitive (.text a))).bind fun _ =>
      (expect (readGlobal "f") v).bind fun _ =>
        expect (invoke v) (.primitive (.text b))

theorem checks_iff :
    Trace (checks v claim) s () t ↔ EvalGlobal.Checks s v claim ∧ s = t := by
  cases claim with
  | binding _ initial _ =>
    rw [checks,Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff,and_iff_right rfl]
    exact Iff.rfl
  | single =>
    rw [checks,then_iff]
    constructor
    · rintro ⟨u,test,call⟩
      obtain ⟨hit,rfl⟩ := (expect_iff (evaluate_eq ..)).mp test
      obtain ⟨result,rfl⟩ := (expect_iff (invoke_eq ..)).mp call
      exact ⟨⟨hit,result⟩,rfl⟩
    · rintro ⟨⟨hit,result⟩,rfl⟩
      exact ⟨_,(expect_iff (evaluate_eq ..)).mpr ⟨hit,rfl⟩,
        (expect_iff (invoke_eq ..)).mpr ⟨result,rfl⟩⟩
  | duplicate =>
    rw [checks,then_iff]
    constructor
    · rintro ⟨u,first,rest⟩
      obtain ⟨a,rfl⟩ := (expect_iff (invoke_eq ..)).mp first
      obtain ⟨w,read,call⟩ := then_iff.mp rest
      obtain ⟨same,rfl⟩ := (expect_iff (readGlobal_eq ..)).mp read
      obtain ⟨b,rfl⟩ := (expect_iff (invoke_eq ..)).mp call
      exact ⟨⟨a,same,b⟩,rfl⟩
    · rintro ⟨⟨a,same,b⟩,rfl⟩
      exact ⟨_,(expect_iff (invoke_eq ..)).mpr ⟨a,rfl⟩,then_iff.mpr
        ⟨_,(expect_iff (readGlobal_eq ..)).mpr ⟨same,rfl⟩,
        (expect_iff (invoke_eq ..)).mpr ⟨b,rfl⟩⟩⟩

end JsProof.Test262.EvalGlobalComposition
