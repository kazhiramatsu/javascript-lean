import Test262AsyncPromiseCapabilityConstructor

/-!
One script captures the resolver through a temporary identity function. The other supplies an existing promise and its saved resolving pair to a different constructor. Both trigger the native self-resolution TypeError before any then lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (Pair Segment)

def staticResolve (v : Async.Value) : Flow Async.Value := do
  if (← snapshot).override then
    record (.identity v)
    return v
  let .normal out ← resolveAs .intrinsic v | unavailable
  return out

def own (s : State) : Option Pair := do
  let .resolver pair false ← PromiseMethod.lookup "resolve" s.world.globals | none
  return pair

def saveResolver (thenable : Async.Value) : Flow Pair := do
  let cap ← allocate
  let input ← staticResolve thenable
  exposed input cap
  let some pair := own (← snapshot) | unavailable
  record (.capture pair)
  reserve "self" (.promise cap.dest)
  return cap

def capture : Flow Pair := do
  reserve "resolve" Async.undef
  let thenable ← fresh false
  method thenable [.save "resolve" false]
  setOverride true
  let cap ← saveResolver thenable
  setOverride false
  return cap

def raceSelf : Flow Pair := do
  let cap ← capture
  nativeStep (fun w => PromiseMethod.execute w (.invoke "resolve" (.read "self"))) Segment.execute
  return cap

def resolveSelf : Flow Pair := do
  let cap ← allocate
  let .normal _ ← resolveAs (.returning cap) (.promise cap.dest) | unavailable
  return cap

def selfInput (race : Bool) : Flow Pair := if race then raceSelf else resolveSelf

def capturedActions : List Action :=
  [.override true,.identity (.object 0),.capture ⟨0,0⟩,.override false]

theorem restored (s : State) :
    (setOverride false).erase s =
      some ((),{s with override := false,actions := s.actions ++ [.override false]}) ∧
    own {s with override := false} = own s :=
  ⟨rfl,rfl⟩

theorem captured_pair :
    ∃ s, capture.erase {} = some (⟨0,0⟩,s) ∧ s.override = false ∧
      s.actions = capturedActions ∧ own s = some ⟨0,0⟩ ∧
      s.world.read "self" = some (.promise 0) ∧
      s.world.tasks.lookup 0 = some (.pending []) ∧ s.world.claimed = [] :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem self (race : Bool) :
    let id := if race then 1 else 0
    let question := Async.Outcome.fulfilled (.promise 0)
    let answer := Async.Outcome.rejected (.object id)
    ∃ s, (selfInput race).erase {} = some (⟨0,0⟩,s) ∧
      s.world.tasks.fresh = 1 ∧ s.world.tasks.lookup 0 = some (.settled answer) ∧
      s.world.typeErrors = [id] ∧ s.world.tasks.queue = [] ∧ s.override = false ∧
      s.world.trace = [.claim ⟨0,0⟩ question,.self 0 id,.settle 0 answer] ∧
      ∀ later, s.world.attempt ⟨0,0⟩ later = some s.world := by
  cases race <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

end JsProof.Test262.AsyncPromiseCapability
