import Test262AsyncForYieldRead

/-!
Two cut points separate the actual assignment from its observers.
The first callback sees the state at suspension (or after exhaustion).
The second callback sees effects of the inner continue/return and any
required close of the direct outer iterator. No suspended stack escapes
to JavaScript. The checker's None is distinct from an abrupt completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield
open Destructuring (Action State)
open Destructuring.Yielding (Pause locate continueWith returning)
open AsyncForWrite (Input Exit)

def Program.base (p : Program) : AsyncForWrite.Program :=
  { loop := p.loop, form := .generator, observer := ⟨[],.count 0⟩, names := none,
    argumentsSlot := false, sloppyOnly := false, helper := false }

structure First where
  pause : Option Pause
  data : State

def First.done (first : First) : Bool := first.pause.isNone

structure Invocation where
  first : First
  before : State
  id : Nat

inductive Route where
  | exhausted
  | closing
  | completed
  deriving Repr, DecidableEq

structure Last where
  call : Invocation
  route : Route
  result : Exit
  data : State

structure Summary where
  last : Last
  final : State

def beginHead (strict : Bool) (p : Program) (x : Input) : Option First := do
  if p.yields then
    let (.ok pause,d) ← (locate strict 24 p.loop.target x.value []).run x.data | none
    return ⟨some pause,d⟩
  let (.ok (),d) ← (AsyncForWrite.iteration strict false p.base x.value).run x.data | none
  return ⟨none,d⟩

-- A successful request exposes the iterator result with an undefined
-- value. The done bit is determined by the actual suspension.
def check (done : Bool) : Check → Action Unit
  | .value v => Destructuring.checked (decide (v = .undef))
  | .done v => Destructuring.checked (decide (v = .flag done))
  | .state op => Destructuring.Write.observe false op

def invoke (p : Program) (first : First) (id : Nat) : Option Invocation := do
  let (.ok (),before) ← (Destructuring.commands (check first.done) p.first).run first.data | none
  return ⟨first,before,id⟩

def afterNext (strict : Bool) (p : Program) (pause : Pause) (v : Destructuring.Value) :
    Action Unit := do
  continueWith strict pause v
  Destructuring.commands (Destructuring.Write.observe false) p.loop.body
  Destructuring.test false (.bump "iterCount")

def resumeNext (strict : Bool) (p : Program) (call : Invocation)
    (v : Destructuring.Value) : Option Last := do
  let some pause := call.first.pause | none
  let (r,d) ← (afterNext strict p pause v).run call.before
  match r with
  | .ok () => return ⟨call,.exhausted,.ok (),d⟩
  | .error e => return ⟨call,.closing,.error e,d⟩

-- Called only by the await continuation of a return request. A return on
-- a completed generator must not repeat any earlier iterator cleanup.
def resumeReturn (call : Invocation) : Option Last := do
  let some pause := call.first.pause | return ⟨call,.completed,.ok (),call.before⟩
  let (r,d) ← (returning pause .undef).run call.before
  match r with
  | .ok .undef => return ⟨call,.closing,.ok (),d⟩
  | .ok _ => none
  | .error e => return ⟨call,.closing,.error e,d⟩

def inspect (p : Program) (last : Last) : Option Summary := do
  match last.result,p.second with
  | .ok (),.success checks =>
    let (.ok (),final) ← (Destructuring.commands (check true) checks).run last.data | none
    return ⟨last,final⟩
  | .error e,.rejects _ checks kind =>
    let (.ok (),final) ← (do
      Destructuring.commands (Destructuring.Write.observe false) checks
      Destructuring.checked (decide (AsyncForBinding.fault e = some kind))
      : Action Unit).run last.data | none
    return ⟨last,final⟩
  | _,_ => none

end JsProof.Test262.AsyncForYield
