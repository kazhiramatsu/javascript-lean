import Test262AsyncEvalParamsCall

/-!
In a realm with pristine constructors, the newly created SyntaxError object has the intrinsic SyntaxError constructor and prototype. A callback compares either the constructor identity (synchronous) or instanceof (async). An assertion failure short-circuits the second probe and rejects the first child in the async case. Both final handlers call $DONE.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
inductive Probe where
  | matches
  | property
  deriving Repr, DecidableEq

structure Attempt where
  probes : List Probe := []
  success : Bool := false
  deriving Repr, DecidableEq

def Order.probes : Order → List Probe
  | .exceptionFirst => [.matches,.property]
  | .propertyFirst => [.property,.matches]

def examine (order : Order) (caught stable : Bool) : Attempt :=
  match order with
  | .exceptionFirst => if caught then ⟨order.probes,stable⟩ else ⟨[.matches],false⟩
  | .propertyFirst => if stable then ⟨order.probes,caught⟩ else ⟨[.property],false⟩

theorem examined (order : Order) (caught stable : Bool) :
    (examine order caught stable).success = true ↔ caught = true ∧ stable = true := by
  cases order <;> cases caught <;> cases stable <;> decide

theorem all_probes (order : Order) : examine order true true = ⟨order.probes,true⟩ := by
  cases order <;> rfl

inductive Route where
  | immediate (seen : Attempt)
  | later (rejected : Bool) (handler : Attempt)
  deriving Repr

def route (client : Client) (expected : Constructor) (stable : Bool) :
    Completion → Option Route
  | .thrown =>
    match client with
    | .immediate => some (.immediate (examine .exceptionFirst (expected == .syntax) stable))
    | _ => none
  | .suspended =>
    match client with
    | .immediate => some (.immediate (examine .exceptionFirst false stable))
    | _ => none
  | .promise rejected =>
    match client with
    | .rejection order => some (.later rejected (examine order (expected == .syntax) stable))
    | _ => none

def Program.observe (p : Program) (old : Global) (r : Result) : Option Route :=
  route p.client p.expected (same (property r.state.global) (property old)) r.completion

inductive Reaction where
  | watch
  | report
  deriving Repr, DecidableEq

abbrev Job := Async.Job Reaction

structure Observation where
  checked : Attempt := {}
  signals : List Async.Value := []
  deriving Repr, DecidableEq

abbrev World := AsyncEdge.World Reaction Observation

def syntaxObject : Async.Value := .object 0
def syntaxRejection := Async.Outcome.rejected syntaxObject
def testError := Async.Value.testError 0

def Route.begin : Route → AsyncEdge.Transition Reaction Observation
  | .immediate tests => some (⟨tests,[]⟩,[])
  | .later rejected _ =>
    some ({},[.alloc,.settle 0 (if rejected then syntaxRejection else Async.unitResult),
      .alloc,.on 0 .watch,.alloc,.on 1 .report])

def Route.react (r : Route) (_ : Nat) (w : Observation) :
    Job → AsyncEdge.Transition Reaction Observation
  | (.watch,.rejected (.object 0)) =>
    match r with
    | .immediate _ => none
    | .later _ handler =>
      let child := if handler.success then Async.unitResult else Async.Outcome.rejected testError
      some ({w with checked := handler},[.settle 1 child])
  | (.watch,.fulfilled v) =>
    some ({w with signals := w.signals ++ [v]},[.settle 1 Async.unitResult])
  | (.report,.fulfilled v) | (.report,.rejected v) =>
    some ({w with signals := w.signals ++ [v]},[.settle 2 Async.unitResult])
  | _ => none

def Route.accept (r : Route) (w : Observation) : Bool :=
  let reports := match r with | .immediate _ => [] | .later .. => [Async.undef]
  w.checked.success && decide (w.signals = reports)

def Route.driver (r : Route) : AsyncEdge.Driver Reaction Observation :=
  ⟨r.begin,r.react,r.accept⟩

end JsProof.Test262.AsyncEvalParams
