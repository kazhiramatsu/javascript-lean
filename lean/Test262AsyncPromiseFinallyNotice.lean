import Test262AsyncPromiseFinallyLaunch

/-!
Inspect the observed receiver list at the callback, before the host reaction executes. Calling the stored thunk or thrower is separate from the intervening promise resolution. Formatting a diagnostic from an unexpected fulfillment of a MyError chain is outside this grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome bind_some)
open PromiseMethod (Pair World Segment)

def State.attempt (s : State) (cap : Pair) (r : Outcome) : Option State := do
  return s.replace (← s.world.attempt cap r)

def State.handler (s : State) (cap : Pair) (r : Outcome) (arity : Nat) : State :=
  s.replace ((s.world.log (.handler cap.dest r)).log (.argumentCount arity))

def State.report (s : State) (v : Async.Value) (cap : Pair) :=
  (s.replace (s.world.report v)).attempt cap Async.unitResult

def State.assertions (s : State) (cap : Pair) (xs : List Bool) : Option State :=
  let answer := verify s.world xs
  (s.replace answer.2).attempt cap answer.1

def observeCalls (s : State) (reject : Bool) (total hits index : Nat) : List Bool :=
  let selected := s.on 1
  let seen := [s.publicCalls.length == total,selected.length == hits]
  match select selected index with
  | none => seen ++ [false]
  | some call =>
    let absent := (argument call.route.arguments 1).isNone
    let outcome := (call.get false).bind Generated.invoke
    let expected := Async.outcome reject original
    let same := decide (outcome = some expected)
    seen ++ [absent,same] ++ (if reject then [outcome.any Outcome.isRejection] else [])

def observed (f : File) (s : State) (cap : Pair) (r : Outcome) : Option State :=
  match f with
  | .resolving .. => none
  | .thunk false .. =>
    match r with
    | .fulfilled _ => s.report Async.undef cap
    | .rejected e => s.report e cap
  | .thunk true .. =>
    match r with
    | .fulfilled _ => none
    | .rejected e => s.report (if e = original then Async.undef else e) cap
  | .count _ n => s.assertions cap [s.count == n]
  | .reuse reject _ total hits index =>
    s.assertions cap (observeCalls s reject total hits index)

def observer (f : File) (s : State) (cap : Pair) (r : Outcome) : Option State :=
  let t := {s with observed := s.observed ++ [r]}
  if f.helper || f.initial.isRejection == r.isRejection then
    observed f (t.handler cap r 1) cap r
  else if r.isRejection then
    -- No onRejected was supplied. Reject the child with the same reason.
    (t.replace (t.world.log (.handler cap.dest r))).attempt cap r
  else
    -- The unexpected-success callback throws a new Test262Error.
    let u := t.handler cap r 1
    (u.replace {u.world with nextObject := u.world.nextObject+1}).attempt cap
      (.rejected (.testError u.world.nextObject))

variable {s t : State} {cap : Pair} {r : Outcome} {v : Async.Value} {f : File}

theorem attempt_segment (h : s.attempt cap r = some t) : Segment s.world t.world := by
  unfold State.attempt at h
  obtain ⟨_,done,h⟩ := bind_some h
  cases h
  exact Segment.attempt done

theorem handler_segment (s : State) (cap : Pair) (r : Outcome) (n : Nat) :
    Segment s.world (s.handler cap r n).world :=
  (Segment.log _ (.handler cap.dest r) rfl (fun _ => rfl)).trans
    (Segment.log _ (.argumentCount n) rfl (fun _ => rfl))

theorem report_segment (h : s.report v cap = some t) : Segment s.world t.world :=
  (Segment.report _ _).trans (attempt_segment h)

theorem assertions_segment {xs : List Bool} (h : s.assertions cap xs = some t) :
    Segment s.world t.world :=
  (verify_segment _ xs).trans (attempt_segment h)

theorem observed_segment (h : observed f s cap r = some t) :
    Segment s.world t.world := by
  cases f with
  | resolving => cases h
  | thunk reject =>
    cases reject <;> cases r <;> first | exact report_segment h | cases h
  | _ => exact assertions_segment h

theorem observer_segment (h : observer f s cap r = some t) :
    Segment s.world t.world := by
  unfold observer at h
  dsimp only at h
  split at h
  · exact (handler_segment {s with observed := s.observed ++ [r]} cap r 1).trans
      (observed_segment h)
  · split at h
    · exact (Segment.log _ (.handler cap.dest r) rfl (fun _ => rfl)).trans (attempt_segment h)
    · exact ((handler_segment s cap r 1).trans (Segment.object _)).trans (attempt_segment h)

end JsProof.Test262.AsyncPromiseFinally
