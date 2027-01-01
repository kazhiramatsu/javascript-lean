import FlowDataViewDirectBind

/-!
Construction commits view slots before the name is assigned. The
abrupt branch checks the thrown fault against the changed scope.
Equality checks evaluate the actual and expected value separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewDirectComposition
open Objects Objects.DataViews Flow.Linear DataViewDirect
open DataViewRange (State)
open DataViewBytes (World Offset)
open DataViewFlow (Trace)
open DataViewBytesComposition (inside inside_eq)
open TypedArrayBrands (V)
variable {h t u : World} {r : Request} {args : Operands} {item : Statement} {event : Event}
  {xs ys p : DataViewDirect.Program} {log : List Event} {strict : Bool}


open Construction

def install (name : String) (v : Construction.View) : Code World Event :=
  .read fun h =>
    .write {h with scope := commit h.scope v}
      ((setName name (.object v.created.object)).bind fun _ => .done (.created name v))

def statement : Statement → Code World Event
  | .bind name freshName init =>
    (declare name freshName init).bind fun _ => .done (.bound name)
  | .view name freshName r => .read fun h =>
    if (h.scope.heap.lookup name).isNone = freshName then
      (perform r).bind fun
        | .ok v => install name v
        | .error _ => .blocked "expected normal completion"
    else .blocked "inconsistent declaration"
  | .abrupt expected r =>
    (perform r).bind fun
      | .ok _ => .blocked "expected constructor error"
      | .error e => .read fun t => insist (expected.accepts t.scope e) (.done (.caught e))
  | .check what expected => .read fun h =>
    fetch (what.eval h.scope) fun x =>
      fetch (expected.eval h.scope) fun y =>
        insist (Properties.same x y) (.done (.same x))

theorem statement_eq (item : Statement) (h : World) :
    effect (statement item) h = DataViewDirect.step h item := by
  cases item with
  | bind name freshName init =>
    rw [statement,resume,declare_eq,step]
    cases DataViewDirect.bind h name freshName init <;> rfl
  | view name freshName r =>
    rw [statement,effect,step]
    split
    · rw [Flow.Linear.sequence,perform_eq]
      cases r.resolve h with
      | none => rfl
      | some a =>
        dsimp only [Bind.bind,Option.bind]
        cases a.execute r.construct with
        | mk result last => cases result <;> rfl
    · rfl
  | abrupt expected r =>
    rw [statement,Flow.Linear.sequence,perform_eq,step]
    cases r.resolve h with
    | none => rfl
    | some a =>
      dsimp only [Bind.bind,Option.bind]
      cases a.execute r.construct with
      | mk result last =>
        cases result with
        | ok => rfl
        | error e =>
          change effect (insist (expected.accepts last e) (.done (Event.caught e))) {h with scope := last} = _
          rw [Flow.Linear.test]
          rfl
  | check what expected =>
    rw [statement,effect,step]
    apply lookup_eq
    intro
    apply lookup_eq
    intro
    rw [Flow.Linear.test]
    rfl

theorem statement_iff :
    Trace (statement item) h event t ↔ Step h item event t := by
  rw [Trace,trace_iff,statement_eq,step_iff]

theorem installed {name : String} {freshName : Bool}
    (done : Trace (statement (.view name freshName r)) h event t) :
    ∃ args v u, r.resolve h = some args ∧ Succeeded args r.construct v u ∧
    event = .created name v ∧ DataViewTable.slots t.scope.heap v.created.object = some v.slot ∧
    v.created.prototype = prototype ∧ args.object = .object v.slot.buffer :=
  (statement_iff.mp done).installed

theorem thrown {err : Thrown} (done : Trace (statement (.abrupt err r)) h event t) :
    ∃ a fault, r.resolve h = some a ∧
      Constructs (a.input r.construct) fresh a.scope (.error fault,t.scope) ∧
      event = .caught fault ∧ err.accepts t.scope fault = true :=
  (statement_iff.mp done).error

end JsProof.Test262.DataViewDirectComposition
