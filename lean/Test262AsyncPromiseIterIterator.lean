import Test262AsyncPromiseIterSyntax

/-!
ECMA-262 (2025) §§7.4.2–7.4.11, 27.2.4.1–27.2.4.5.
Iterator lookup, invocation, stepping and abrupt completions. Effects are
listed in execution order, including user counters. Only the native
promise constructor and unmodified built-in resolve are admitted here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

inductive Event where
  | resolveGet | symbolGet | enter | nextGet | advance | doneGet | valueGet
  | resolveCall | thenGet | thenCall | returnGet | close | increment | returned | failHost
  deriving Repr, DecidableEq

abbrev Trace := List Event

def increment (enabled : Bool) : Trace := if enabled then [.increment] else []

/-- The string iterator advances by one ECMAScript code point per result.
Each result is a string of either one or two original code units. -/
def points : Text → List Text
  | [] => []
  | [u] => [[u]]
  | u :: v :: tail =>
    if Text.SurrogatePair u v then [u,v] :: points tail
    else [u] :: points (v::tail)

theorem points_join : ∀ s : Text, (points s).flatten = s
  | [] => rfl
  | [_] => rfl
  | u :: v :: tail => by
    rw [points]
    split
    · rw [List.flatten_cons,points_join tail]; rfl
    · rw [List.flatten_cons,points_join (v :: tail)]; rfl

theorem points_pair {u v : Nat} {tail : Text} (pair : Text.SurrogatePair u v) :
    points (u::v::tail) = [u,v] :: points tail := by
  rw [points,ite_eq_left pair]

theorem points_unit {u v : Nat} {tail : Text} (single : ¬ Text.SurrogatePair u v) :
    points (u::v::tail) = [u] :: points (v::tail) := by
  rw [points,ite_eq_right single]

inductive Iterator where
  | native (items : List Text)
  | custom (it : Custom)
  deriving Repr

inductive Called where
  | primitive (result : Scalar)
  | object (i : Iterator)
  deriving Repr

inductive Method where
  | abrupt (why : Failure)
  | absent
  | callable (count : Bool) (result : Called)
  deriving Repr

def Subject.methodOf : Subject → Method
  | .scalar .null | .scalar .undef => .abrupt .typeError
  | .scalar (.text s) => .callable false (.object (.native (points s)))
  | .scalar _ | .errorObject => .absent
  | .emptyArray => .callable false (.object (.native []))
  | .property .null | .property .undef => .absent
  | .property _ => .abrupt .typeError
  | .method counted x => .callable counted (.primitive x)
  | .getter saved => .abrupt (if saved then .saved else .fresh)
  | .iterator it => .callable it.enter (.object (.custom it))

def acquire (arg : Subject) : Except Failure Iterator × Trace :=
  match arg.methodOf with
  | .abrupt reason => (.error reason,[.symbolGet])
  | .absent => (.error .typeError,[.symbolGet])
  | .callable count result =>
    let log := [.symbolGet,.enter] ++ increment count
    match result with
    | .primitive _ => (.error .typeError,log)
    | .object it => (.ok it,log ++ [.nextGet])

theorem assigned_typeError (v : Scalar) :
    acquire (.property v) = (.error .typeError,[.symbolGet]) := by
  cases v <;> rfl

theorem returned_typeError (count : Bool) (v : Scalar) :
    acquire (.method count v) = (.error .typeError,[.symbolGet,.enter] ++ increment count) := rfl

theorem getter_abrupt (saved : Bool) :
    acquire (.getter saved) = (.error (if saved then .saved else .fresh),[.symbolGet]) := rfl

theorem text_iterator (s : Text) :
    acquire (.scalar (.text s)) = (.ok (.native (points s)),[.symbolGet,.enter,.nextGet]) := rfl

inductive ValueAccess where
  | value (x : Scalar)
  | raises (count : Bool) (reason : Failure)
  | trap
  deriving Repr

def Guarded.field : Guarded → ValueAccess
  | .empty => .value .undef
  | .throwFresh => .raises false .fresh
  | .failHost => .trap

structure ResultObject where
  done : Except Failure Bool
  value : ValueAccess

def Next.advance : Next → Except Failure ResultObject
  | .throws => .error .saved
  | .badDone value => .ok ⟨.error .saved,value.field⟩
  | .badValue count => .ok ⟨.ok false,.raises count .saved⟩

inductive Pull where
  | abrupt (reason : Failure)
  | more (x : Scalar)
  | exhausted
  deriving Repr

/-- The Done bit of the iterator record is updated even on a thrown
getter. Reading value is conditional on successful, false done. -/
structure Step where
  result : Pull
  finished : Bool
  effects : Trace
  deriving Repr

def readValue (v : ValueAccess) : Step :=
  match v with
  | .value x => ⟨.more x,false,[.valueGet]⟩
  | .raises count reason => ⟨.abrupt reason,true,.valueGet :: increment count⟩
  | .trap => ⟨.more .undef,false,[.valueGet,.failHost]⟩

def Step.prepend (s : Step) (log : Trace) : Step :=
  {s with effects := log ++ s.effects}

def inspect (obj : ResultObject) : Step :=
  match obj.done with
  | .error r => ⟨.abrupt r,true,[.doneGet]⟩
  | .ok true => ⟨.exhausted,true,[.doneGet]⟩
  | .ok false => (readValue obj.value).prepend [.doneGet]

def stepValue (answer : Except Failure ResultObject) : Step :=
  match answer with
  | .error r => ⟨.abrupt r,true,[]⟩
  | .ok result => inspect result

def Custom.step (it : Custom) : Step :=
  (stepValue it.next.advance).prepend (.advance :: increment it.advance)

def close (hasReturn finished : Bool) : Trace :=
  if finished then [] else
    if hasReturn then [.returnGet,.close,.returned] else [.returnGet]

theorem done_skips_value (why : Failure) (v : ValueAccess) :
    inspect ⟨.error why,v⟩ = ⟨.abrupt why,true,[.doneGet]⟩ := rfl

theorem exhausted_skips_value (v : ValueAccess) :
    inspect ⟨.ok true,v⟩ = ⟨.exhausted,true,[.doneGet]⟩ := rfl

theorem step_no_close {input : Except Failure ResultObject} {why : Failure}
    (bad : (stepValue input).result = .abrupt why) (hasReturn : Bool) :
    (stepValue input).finished = true ∧ close hasReturn (stepValue input).finished = [] := by
  cases input with
  | error => exact ⟨rfl,rfl⟩
  | ok obj =>
    obtain ⟨done,v⟩ := obj
    cases done with
    | error => exact ⟨rfl,rfl⟩
    | ok d =>
      cases d with
      | true => cases bad
      | false =>
        cases v with
        | raises => exact ⟨rfl,rfl⟩
        | _ => cases bad

/-- If the abrupt completion instead comes after a successful pull,
IteratorClose must inspect return, and invoke an installed method. -/
theorem after_value_close {input : Except Failure ResultObject} {value : Scalar}
    (ok : (stepValue input).result = .more value) :
    close true (stepValue input).finished = [.returnGet,.close,.returned] := by
  cases input with
  | error => cases ok
  | ok obj =>
    obtain ⟨done,v⟩ := obj
    cases done with
    | error => cases ok
    | ok d =>
      cases d with
      | true => cases ok
      | false =>
        cases v with
        | raises => cases ok
        | _ => rfl

def nativeEvents : List Text → Trace
  | [] => [.advance,.doneGet]
  | _ :: xs =>
    [.advance,.doneGet,.valueGet,.resolveCall,.thenGet,.thenCall] ++ nativeEvents xs

structure Attempt where
  result : Except Failure (List Text)
  effects : Trace

def prepare (arg : Subject) : Option Attempt := do
  let (got,events) := acquire arg
  let logged := .resolveGet :: events
  match got with
  | .error e => return ⟨.error e,logged⟩
  | .ok (.native items) => return ⟨.ok items,logged ++ nativeEvents items⟩
  | .ok (.custom it) =>
    let s := it.step
    let .abrupt r := s.result | none
    return ⟨.error r,logged ++ s.effects ++ close it.hasReturn s.finished⟩

theorem acquisition_abrupt {arg : Subject} {e : Failure} {log : Trace}
    (bad : acquire arg = (.error e,log)) :
    prepare arg = some ⟨.error e,.resolveGet :: log⟩ := by
  unfold prepare
  rw [bad]
  rfl

theorem custom_abrupt (it : Custom) :
    it.step.result = .abrupt .saved ∧
    close it.hasReturn it.step.finished = [] ∧
    prepare (.iterator it) = some ⟨.error .saved,
      ([.resolveGet,.symbolGet,.enter] ++ increment it.enter ++ [.nextGet]) ++ it.step.effects⟩ := by
  obtain ⟨enter,advance,next,hasReturn⟩ := it
  cases next <;> exact ⟨rfl,rfl,by simp only [prepare,acquire,Subject.methodOf,Custom.step,
    Next.advance,stepValue,inspect,readValue,Step.prepend,close,ite_true,List.append_nil,
    List.cons_append,List.nil_append] <;> rfl⟩

end JsProof.Test262.AsyncPromiseIter
