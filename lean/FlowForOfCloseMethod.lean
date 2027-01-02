import FlowForOfGenerator
import Test262ForOfCloseData

/-!
Getter access and method invocation are separate observable steps.
They emit events independently of whether the source increments a
counter. Only a callable result can reach the call step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfCloseComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Pull Scalar ReturnMethod ReturnResult Final)
open ForOfComposition (Closing Implements Actions Models Execution execution_iff)
open ForOf.Close (Lookup Producer Next Event Probe Seen CleanupFor)
abbrev World := ForOf.Close.State
abbrev Program := ForOf.Close.Plan
variable {s t : World} {p : Program} {r : Final World}


def emit (e : Event) : Code World Unit :=
  .read fun s => .write {s with trace := s.trace ++ [e]} (.done ())

def acquire : Lookup → Code World ReturnMethod
  | .missing => .done .absent
  | .getterNull => .read fun s => .write {s with gets := s.gets+1} (.done .absent)
  | .getterError err => .done (.getterThrows err)
  | .number _ | .text _ => .done .nonCallable
  | .method .. => .done .callable

def invoke : Lookup → Code World ReturnResult
  | .method counted result => .read fun s =>
    if counted then .write {s with returns := s.returns+1} (.done result) else .done result
  | _ => .done (.thrown .typeError)

def hooks (src : Producer) : Closing World where
  get := (emit .getReturn).bind fun _ => match src with
    | .object ob => acquire ob.lookup
    | _ => .done .callable
  call := (emit .callReturn).bind fun _ => match src with
    | .object ob => invoke ob.lookup
    | _ => .read fun s => (isolate s.g ForOfComposition.interrupt).bind fun pair =>
        .write {s with g := pair.2} (.done .object)

theorem acquire_eq (code : Lookup) (s : World) :
    effect (acquire code) s = some (ForOf.Close.acquire code s) := by
  cases code <;> rfl

theorem invoke_eq (code : Lookup) (s : World) :
    effect (invoke code) s = some (ForOf.Close.invoke code s) := by
  cases code with
  | method count result => cases count <;> rfl
  | _ => rfl

theorem hook_model (src : Producer) : Implements (hooks src) (CleanupFor src) := by
  constructor
  · intro s
    cases src with
    | object code => exact acquire_eq code.lookup _
    | _ => rfl
  · intro s
    cases src with
    | object code => exact invoke_eq code.lookup _
    | _ =>
      dsimp only [hooks]
      rw [sequence]
      have seen : effect (emit .callReturn) s = some ((),s.emit .callReturn) := rfl
      rw [seen]
      dsimp only [Bind.bind,Option.bind,effect]
      rw [sequence,isolate_eq,ForOfComposition.interrupt_eq]; rfl

theorem close_iff {src : Producer} {e out : Exit} :
    Trace (ForOfComposition.close (hooks src) e) s out t ↔ (CleanupFor src).close e s = (out,t) :=
  ForOfComposition.close_iff (hook_model src)

end JsProof.Test262.ForOfCloseComposition
