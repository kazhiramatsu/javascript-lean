import Test262DynamicFunction
import JModelOrderedActions
import FlowClassLinearGuard
import FlowLinearGuard

/-!
Start the call log entry before executing a conversion method. A setter
or counter writes to the original binding. Unsupported operations block,
whereas a JavaScript throw returns an abrupt completion and the updated
trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
abbrev RunResult (A : Type) := Flow.Linear.Code Trace (OrderedActions.Result Scalar A)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

def invoke (m : Method) : RunResult Scalar :=
  .read fun s =>
    let t := {s with calls := m::s.calls}
    .write t <| match m with
      | .constant v => .done (.ok v)
      | .raise e => .done (.abrupt e)
      | .set x v result =>
        fetch (write t x (.primitive v)) fun after => .write after (.done (.ok result))
      | .counter x stem =>
        match s.bindings.lookup x with
        | some (.primitive (.natural n)) =>
          insist (decide (n < 9007199254740991)) <|
          fetch (write t x (.primitive (.natural (n+1)))) fun after =>
            .write after <| fetch (checkedAppend stem (NumberText.digits (n+1))) fun text =>
            .done (.ok (.literal (.text text)))
        | _ => .blocked "counter requires a natural number binding"

theorem method : OrderedActions.Implements invoke applyMethod := by
  intro m s
  cases m with
  | constant | raise => rfl
  | set x v result =>
    rw [invoke,effect,effect,Flow.Linear.lookup]
    rfl
  | counter x stem =>
    rw [invoke,effect,effect,applyMethod]
    dsimp only
    cases s.bindings.lookup x with
    | none => rfl
    | some item =>
      cases item with
      | primitive p =>
        cases p with
        | natural n =>
          dsimp only
          rw [Flow.Linear.test,Flow.Linear.lookup]
          change _ = ((guard (decide (n < 9007199254740991)) : Option Unit) >>= fun _ => _)
          apply ModuleLogic.transition rfl
          intro _
          apply ModuleLogic.transition rfl
          intro after
          rw [effect,Flow.Linear.lookup]
          rfl
        | _ => rfl
      | _ => rfl

def primitive : Item → RunResult Scalar
  | .primitive p | .boxed p => .done (.ok p)
  | .plain => .done (.ok (.literal (.text (Assignments.ascii "[object Object]"))))
  | .custom m => invoke m

theorem converted : OrderedActions.Implements primitive toPrimitive := by
  intro item h
  cases item with
  | custom m => exact method m h
  | _ => rfl

def asText (a : Item) : RunResult Values.Text :=
  chain (primitive a) fun p => fetch p.print fun str => .done (.ok str)

theorem text : OrderedActions.Implements asText toText := by
  intro a s
  rw [asText,chain,Flow.Linear.sequence,converted,toText]
  apply ModuleLogic.transition rfl
  rintro ⟨out,after⟩
  cases out with
  | abrupt => rfl
  | ok =>
    dsimp only
    rw [Flow.Linear.lookup]
    rfl

end JsProof.JSCert.Registered.FunctionMaker
