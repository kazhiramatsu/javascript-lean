import FlowConstructorCheckNew
import FlowClassStringCodeCatch
import FlowPropertiesSteps
import FlowClassLinearLift
import Test262MethodChecks

/-!
A failed construction has an observable exception, unlike a blocked
source. Evaluate the target and arguments with the original allocation
counter. A handler runs only after the VM sees the expected TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.MethodProfile
open Objects Test262 MethodFacts
open Properties (Table Method)
open Constructors (Library Path)
open Flow (Runs)
open Flow.ObjectEffect (require require_iff)
open PropertyComposition (Code seq seq_iff Invocation)

variable {sys : Flow.System (Heap Unit) Invocation Unit}
  {table : Table} {path : Path} {alias : String} {h t : Heap Unit}
  {now : Values.Number} {start : Nat} {entry : Method} {call : Calls Unit}

def invoke (table : Table) (path : Path) (alias : String) (now : Values.Number)
    (start : Nat) : Code Unit :=
  (Flow.Linear.inject (Flow.Linear.isolate start
    (Flow.Linear.closed (ConstructorCheck.attempt table now (attempt path alias))))).bind
      fun output => require (decide (output.2 = start))

theorem invoke_iff :
    Runs sys (invoke table path alias now start) h () t ↔
      Constructors.EvaluateNew table now (attempt path alias) start .typeError start ∧ h = t := by
  rw [invoke,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,n⟩,u,run,last⟩
    obtain ⟨same,rfl⟩ := require_iff.mp last
    have eq : n = start := of_decide_eq_true same
    subst n
    obtain ⟨done,rfl⟩ := Flow.Linear.isolate_iff.mp (Flow.Linear.inject_iff.mp run)
    exact ⟨ConstructorCheck.attempt_iff.mp
      ((Flow.Linear.closed_iff (sys:=ConstructorCheck.system)).mp done),rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨((),start),h,Flow.Linear.inject_iff.mpr (Flow.Linear.isolate_iff.mpr
      ⟨(Flow.Linear.closed_iff (sys:=ConstructorCheck.system)).mpr
        (ConstructorCheck.attempt_iff.mpr ok),rfl⟩),require_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def caughtNew (table : Table) (path : Path) (alias : String) (handler : Handler)
    (now : Values.Number) (start : Nat) : Code Unit :=
  seq (invoke table path alias now start) (Flow.Linear.inject (HandlerFlow.catches handler))

theorem caught_iff {handler : Handler} :
    Runs sys (caughtNew table path alias handler now start) h () t ↔
    Constructors.EvaluateNew table now (attempt path alias) start .typeError start ∧
      handler.Passed ∧ h = t := by
  rw [caughtNew,seq_iff]
  constructor
  · rintro ⟨_,first,last⟩
    obtain ⟨ok,rfl⟩ := invoke_iff.mp first
    obtain ⟨passed,rfl⟩ := HandlerFlow.catches_iff.mp (Flow.Linear.inject_iff.mp last)
    exact ⟨ok,passed,rfl⟩
  · rintro ⟨ok,passed,rfl⟩
    exact ⟨_,invoke_iff.mpr ⟨ok,rfl⟩,
      Flow.Linear.inject_iff.mpr (HandlerFlow.catches_iff.mpr ⟨passed,rfl⟩)⟩

end JsProof.JSCert.Registered.MethodProfile
