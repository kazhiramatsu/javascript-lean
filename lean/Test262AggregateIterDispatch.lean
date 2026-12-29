import Test262AggregateIterRealm

/-!
ECMA-262 §§7.4 and 20.5.7. Capture next once. Calls check method, receiver and zero arguments. Missing errors means GetMethod on undefined, which cannot be boxed. An unhandled source shape remains unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def dispatch (sc : Scenario) : Calls Memory
  | 24,.object 21,[],h =>
    let t := mark h .getter
    match sc with
    | .failure .methodGetThrows => rejectTest t
    | .failure .methodNotCallable => fresh t plain
    | _ => invalid t
  | 25,.object 21,[],h => openIterator sc h
  | 26,.object i,[],h =>
    let t := mark h .nextGetter
    if h.extra.iterator = some i then
      match sc with
      | .failure .nextGetThrows => rejectTest t
      | .failure .nextNotCallable => fresh t plain
      | _ => invalid t
    else invalid t
  | 27,.object i,[],h =>
    if h.extra.iterator = some i then advance sc h else invalid h
  | 28,.object i,[],h =>
    if h.extra.current = some i then
      match sc with
      | .failure .doneThrows => rejectTest (mark h .doneGetter)
      | .counter _ => (.normal .undef,push (mark h .value) h.extra.count)
      | _ => invalid h
    else invalid h
  | _,_,_,h => invalid h

def hooks (sc : Scenario) : Hooks Memory :=
  ⟨dispatch sc,fun _ i => decide (i = 25 ∨ i = 27)⟩

def convert (sc : Scenario) (h : Store) : V → V → List V → Option End
  | .object 29,.object 23,[] =>
    match sc with
    | .order act => some (.normal (text act.string),push (mark h .convert) act.first)
    | _ => none
  | _,_,_ => none

def ops (sc : Scenario) : Strings.Ops Memory :=
  { ErrorRender.ops (dispatch sc) with
    conversion := {
      get h i k := Objects.get (dispatch sc) h i k (.object i) h.nodes.length
      callable _ v := decide (v = .object 29)
      call := convert sc } }

def Scenario.message : Scenario → V
  | .order _ => .object sender
  | _ => .undef

def post (sc : Scenario) (fuel : Nat) : ErrorSequence.Finish Memory :=
  consume (hooks sc) root symbol arrayRoot fuel

def run (sc : Scenario) (fuel : Nat) :=
  ErrorSequence.invoke (ops sc) (ErrorCause.ordinary (dispatch sc)) (dispatch sc)
    (initial sc) ctor sc.message .undef (post sc fuel)

def started (sc : Scenario) : Store := ((initial sc).allocate (ErrorRender.make proto none)).2

theorem lookup (sc : Scenario) :
    Get (dispatch sc) (initial sc) ctor (varKey "prototype") (.object ctor) 1
      (.normal (.object proto),initial sc) :=
  ⟨_,.own (o:=constructor) rfl rfl,.data⟩

theorem prepared (sc : Scenario) :
    (initial sc).node firstId = none ∧ (started sc).node firstId = some (ErrorRender.make proto none) ∧
    (started sc).extra = (initial sc).extra := ⟨rfl,rfl,rfl⟩

theorem run_iff {sc : Scenario} :
    run sc fuel = some out ↔
    ErrorSequence.Completed (ops sc) (ErrorCause.ordinary (dispatch sc)) firstId
      sc.message .undef (post sc fuel) (started sc) out := by
  rw [run,ErrorSequence.allocated (lookup sc)]
  exact ErrorSequence.phases_iff

def missing : ErrorSequence.Finish Memory := fun _ h => some (.typeError,h)

theorem omitted (sc : Scenario) (h : Store)
    (intrinsic : Get (dispatch sc) h ctor (varKey "prototype") (.object ctor) 1
      (.normal (.object proto),h)) :
    ErrorSequence.invoke (ops sc) (ErrorCause.ordinary (dispatch sc)) (dispatch sc)
      h ctor .undef .undef missing =
      some (.typeError,(h.allocate (ErrorRender.make proto none)).2) := by
  rw [ErrorSequence.allocated intrinsic]
  rfl

end JsProof.Test262.AggregateIter
