import Test262AsyncPromiseInputsSyntax

/-!
Iterator acquisition can fail before any input element is registered. Failure uses a fresh Error or TypeError, or the exact existing Test262Error supplied by a throwing next method. A full dense argument array is evaluated before the native registrations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open PromiseMethod (World Segment)
open AsyncPromiseOrder (State)
open AsyncPromiseIter (Op Trace)
open Async (bind_some)

-- A getter returning an object with a next method fails IsCallable.
-- Nested accessor code in the next method is never entered.
def Bad.iterator : Bad → Option AsyncPromiseIter.Attempt
  | .number n => AsyncPromiseIter.prepare (.scalar (.natural n))
  | .errorObject => AsyncPromiseIter.prepare .errorObject
  | .getterThrows => AsyncPromiseIter.prepare (.getter false)
  | .getterObject _ => some ⟨.error .typeError,[.resolveGet,.symbolGet]⟩
  | .nextThrows => AsyncPromiseIter.prepare (.iterator ⟨false,false,.throws,false⟩)

theorem uncallable (key : Values.Text) :
    (Bad.getterObject key).iterator =
      some ⟨.error .typeError,[.resolveGet,.symbolGet]⟩ := rfl

theorem abrupt_lookup :
    Bad.getterThrows.iterator = some ⟨.error .fresh,[.resolveGet,.symbolGet]⟩ := rfl

theorem abrupt_next :
    Bad.nextThrows.iterator = some ⟨.error .saved,
      [.resolveGet,.symbolGet,.enter,.nextGet,.advance]⟩ := rfl

def missing (arg : Bad) : Option (Fault × Trace) := do
  let ⟨.error kind,log⟩ ← arg.iterator | none
  match kind with
  | .typeError => return (.typeError,log)
  | .fresh => return (.ordinaryError,log)
  | .saved => return (.saved,log)
  | .emptyAggregate => none

theorem missing_total (arg : Bad) :
    ∃ kind trace, missing arg = some (kind,trace) ∧
      .valueGet ∉ trace ∧ .returnGet ∉ trace ∧ .close ∉ trace := by
  cases arg with
  | number | errorObject | getterObject =>
    exact ⟨.typeError,[.resolveGet,.symbolGet],rfl,by simp,by simp,by simp⟩
  | getterThrows =>
    exact ⟨.ordinaryError,[.resolveGet,.symbolGet],rfl,by simp,by simp,by simp⟩
  | nextThrows =>
    exact ⟨.saved,[.resolveGet,.symbolGet,.enter,.nextGet,.advance],rfl,by simp,by simp,by simp⟩

def Fault.obtain (w : World) : Fault → Option (Async.Value × World)
  | .saved => w.eval {} (.read "error")
  | .typeError | .ordinaryError => w.eval {} .errorObject

def reject (s : State) (arg : Bad) : Option (Origin × State) := do
  let (kind,log) ← missing arg
  let (value,w) ← kind.obtain s.world.allocate
  let u ← w.attempt s.world.fresh (.rejected value)
  return (.abrupt s.world.fresh ⟨kind,value,log⟩,s.replace u)

def readArray (w : World) : List PromiseMethod.Expr → Option (List Async.Value × World)
  | [] => some ([],w)
  | x :: rest => do
    let (v,t) ← w.eval {} x
    let (items,u) ← readArray t rest
    return (v :: items,u)

def dense (s : State) (op : AsyncPromiseIter.Op) (identity : Async.Value)
    (xs : List PromiseMethod.Expr) : Option (Origin × State) := do
  let (vs,w) ← readArray s.world xs
  let t := s.replace w
  let (_,u) ← AsyncPromiseOrder.collect t op vs
  return (.array identity (t.makeGroup op vs.length),u)

-- Inline new Error is evaluated before creating the aggregate promise.
-- Named arguments have already been initialized in the prefix.
def argumentState (s : State) : Bad → State
  | .errorObject => s.replace {s.world with nextObject := s.world.nextObject+1}
  | _ => s

def acquire (s : State) (op : AsyncPromiseIter.Op) : Source → Option (Origin × State)
  | .broken bad => reject (argumentState s bad) bad
  | .namedArray => do
    let array ← s.world.read "arg"
    dense s op array []
  | .dense xs => do
    let (array,w) ← s.world.eval {} .newObject
    dense (s.replace w) op array xs

theorem eager_iff {s t : State} {op : AsyncPromiseIter.Op} {identity : Async.Value} {xs} {origin} :
    dense s op identity xs = some (origin,t) ↔ ∃ vs w result,
      readArray s.world xs = some (vs,w) ∧
      AsyncPromiseOrder.collect (s.replace w) op vs = some (result,t) ∧
      origin = .array identity ((s.replace w).makeGroup op vs.length) := by
  unfold dense
  constructor
  · intro h
    obtain ⟨⟨vs,w⟩,evaluated,h⟩ := bind_some h
    obtain ⟨⟨result,_⟩,collect,h⟩ := bind_some h
    cases h
    exact ⟨vs,w,result,evaluated,collect,rfl⟩
  · rintro ⟨vs,w,result,evaluated,collect,rfl⟩
    rw [evaluated]
    change (AsyncPromiseOrder.collect (s.replace w) op vs >>= _) = _
    rw [collect]
    rfl

end JsProof.Test262.AsyncPromiseInputs
