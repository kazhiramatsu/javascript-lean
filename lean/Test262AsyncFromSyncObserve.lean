import Test262AsyncFromSyncJobLaws

/-!
The result object uses the two own fields and the ordinary object
prototype specified by CreateIteratorResultObject. Values are compared
through the primitive Test262 SameValue proof and realm object identity.
Clients never access other fields or mutate the iterator result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
inductive Field where
  | value
  | done
  deriving Repr, DecidableEq

inductive Prototype where
  | object
  | null
  deriving Repr, DecidableEq

structure View where
  prototype : Prototype
  own : List (Field × Async.Value)
  deriving Repr

def view (v : Payload) (done : Bool) : View :=
  ⟨.object,[(.value,v.value),(.done,.scalar (.flag done))]⟩

def View.get (item : View) (field : Field) : Option Async.Value :=
  (item.own.find? (fun pair => decide (pair.1 = field))).map Prod.snd

theorem own_fields (v : Payload) (done : Bool) :
    (view v done).prototype = .object ∧
    (view v done).get .value = some v.value ∧
    (view v done).get .done = some (.scalar (.flag done)) := ⟨rfl,rfl,rfl⟩

def Payload.isTypeError : Payload → Bool
  | .fault _ => true
  | _ => false

inductive Observation where
  | native (actual : Bool)
  | property (field : Field) (present : Bool)
  | prototype (actual : Prototype)
  | field (key : Field) (actual expected : Async.Value)
  | saved (actual : Async.Value)
  | typeError (actual : Bool)
  deriving Repr, DecidableEq

def Observation.ok : Observation → Bool
  | .native b | .property _ b | .typeError b => b
  | .prototype p => decide (p = .object)
  | .field _ x y => x.same y
  | .saved x => x.same Payload.saved.value

def Observation.good : Observation → Prop
  | .native b | .property _ b | .typeError b => b = true
  | .prototype p => p = .object
  | .field _ x y => x = y
  | .saved x => x = Payload.saved.value

theorem Observation.ok_iff (o : Observation) : o.ok = true ↔ o.good := by
  cases o with
  | field _ x y => exact Async.Value.same_iff x y
  | saved x => exact Async.Value.same_iff x _
  | prototype _ => exact decide_eq_true_iff
  | _ => exact Iff.rfl

inductive Expect where
  | shape
  | value (v : Payload)
  | completed (v : Payload)
  | saved
  | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

def checkValue (item : View) (v : Payload) : Observation :=
  .field .value ((item.get .value).getD (.scalar .undef)) v.value

def checkDone (item : View) : Observation :=
  .field .done ((item.get .done).getD (.scalar .undef)) (.scalar (.flag true))

/-- The retained rejection handlers explicitly throw Test262Error if the
    promise instead fulfilled. The other handlers have no rejection arm.
    Their catch or notification handler receives the original reason. -/
def Expect.observe : Expect → Result → Except Async.Value (List Observation)
  | .saved, .reject e => .ok [.saved e.value]
  | .typeError, .reject e => .ok [.typeError e.isTypeError]
  | .saved, .item .. | .typeError, .item .. => .error (.testError 1)
  | _, .reject e => .error e.value
  | .shape, .item v d =>
    let item := view v d
    .ok [.property .value (item.get .value).isSome,
      .property .done (item.get .done).isSome,.prototype item.prototype]
  | .value e, .item v d => .ok [checkValue (view v d) e]
  | .completed e, .item v d => .ok [checkDone (view v d),checkValue (view v d) e]

/-- Source-directed successful trace, independent of the received results. -/
def Expect.expected : Expect → List Observation
  | .saved => [.saved Payload.saved.value]
  | .typeError => [.typeError true]
  | .shape => [.property .value true,.property .done true,.prototype .object]
  | .value v => [.field .value v.value v.value]
  | .completed v => [.field .done (.scalar (.flag true)) (.scalar (.flag true)),
      .field .value v.value v.value]

theorem completed_checks (v w : Payload) (d : Bool) :
    (Expect.completed w).observe (.item v d) =
      .ok [.field .done (.scalar (.flag d)) (.scalar (.flag true)),.field .value v.value w.value] :=
  rfl

theorem shape_checks (v : Payload) (d : Bool) :
    Expect.shape.observe (.item v d) = .ok Expect.shape.expected := rfl

inductive Use where
  | promise
  | single (test : Expect)
  | nested (request : Request) (test : Expect)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  generator : Generator
  use : Use
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.asynchronous (p : Program) : Bool :=
  match p.use with
  | .promise => false
  | _ => true

def Program.expected (p : Program) : List Observation :=
  match p.use with
  | .promise => [.native true]
  | .single e => e.expected
  | .nested _ e => e.expected ++ (Expect.completed .undef).expected

def Program.reports (p : Program) : List Async.Value :=
  if p.asynchronous then [.scalar .undef] else []

end JsProof.Test262.AsyncFromSync
