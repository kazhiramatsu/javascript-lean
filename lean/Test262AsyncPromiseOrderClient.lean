import Test262AsyncPromiseOrderBatch

/-!
The selected handler gets one argument. Missing handlers propagate
their input, but still run as jobs. A sequence assertion can also be
the return expression, in which case it yields the boolean true.
Throw and assertion failure retain the state of the preceding commands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open Async (Outcome)
open PromiseMethod (Pair World number)

def State.find (s : State) (op : AsyncPromiseIter.Op) (arg : Async.Value) : Option Group :=
  s.groups.find? (fun g => g.op == op && g.value == arg)

def arraySame (xs : Rows) (i : Nat) : List Values.Datum → Bool
  | [] => true
  | value::rest =>
    match PromiseMethod.lookup i xs with
    | some (.fulfilled actual) => actual.same (.scalar value) && arraySame xs (i+1) rest
    | _ => false

def test (s : State) (arg : Async.Value) (w : World) : Test → Option Bool
  | .sequence => do
    guard (w.array && w.helpers)
    return PromiseMethod.successive 0 w.sequence
  | .length n => do
    guard w.array
    return w.sequence.length == n
  | .same v => some (arg.same (.scalar v))
  | .aggregate => some (s.find .any arg).isSome
  | .errors n => do
    let g ← s.find .any arg
    return g.count == n
  | .reason i v => do
    let g ← s.find .any arg
    let .rejected actual ← PromiseMethod.lookup i (s.rows g) | none
    return actual.same (.scalar v)
  | .compare xs => do
    let g ← s.find .all arg
    return g.count == xs.length && arraySame (s.rows g) 0 xs

def checked (w : World) : Bool → Outcome × World
  | true => (.fulfilled (.scalar (.flag true)),w.check true)
  | false => PromiseMethod.failed w

def block (s : State) (arg : Async.Value) (w : World) :
    List Command → Option (Outcome × World)
  | [] => some (Async.unitResult,w)
  | .fail::_ => some (.rejected (.testError w.nextObject),{w with nextObject := w.nextObject+1})
  | .returnSequence::_ => do return checked w (← test s arg w .sequence)
  | .push n::xs => do
    block s arg (← w.append {} (.literal (.number (Values.Number.ofNat n)))) xs
  | .assert a::xs => do
    if ← test s arg w a then block s arg (w.check true) xs else return PromiseMethod.failed w

def callback (s : State) (r : Outcome) : Handler → Option (Outcome × World)
  | .absent => some (r,s.world)
  | .done => some (Async.unitResult,(s.world.log (.argumentCount 1)).report (PromiseMethod.value r))
  | .code body => block s (PromiseMethod.value r) (s.world.log (.argumentCount 1)) body

def client (s : State) (child : Pair) (r : Outcome) (link : Link) : Option World := do
  let (answer,w) ← callback s r (link.choose r)
  w.attempt child answer

theorem absent (s : State) (child : Pair) (r : Outcome) (link : Link)
    (miss : link.choose r = .absent) : client s child r link = s.world.attempt child r := by
  rw [client,miss]
  rfl

theorem fail_preserves (s : State) (x : Async.Value) (w : World) (rest : List Command) :
    block s x w (.fail::rest) =
      some (.rejected (.testError w.nextObject),{w with nextObject := w.nextObject+1}) := rfl

theorem sequence_result {s : State} {x : Async.Value} {w : World} {rest : List Command}
    (ready : w.array = true) (helper : w.helpers = true) :
    block s x w (.returnSequence::rest) =
      some (checked w (PromiseMethod.successive 0 w.sequence)) := by
  rw [block,test,ready,helper]
  rfl

theorem callback_throw {s : State} {child : Pair} {r : Outcome} {link : Link}
    {w : World} {e : Async.Value} (thrown : callback s r (link.choose r) = some (.rejected e,w)) :
    client s child r link = w.attempt child (.rejected e) := by
  rw [client,thrown]
  rfl

end JsProof.Test262.AsyncPromiseOrder
