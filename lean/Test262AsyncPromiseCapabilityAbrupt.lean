import Test262AsyncPromiseCapabilityIterator

/-!
Exact pre-subscription outcomes. A custom throwing resolver is not the native resolving function. It leaves the inner shared pair unused. The outer rejection is initially unhandled and the observer then removes that status.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open Async (Outcome)

def thrown := Async.Value.testError 0

def emptyLog (poison : Bool) : List Action :=
  [.create 0,.enter 0,.resolveRead poison,.arrayNext .done,.array (.object 1),
   .throws 0 (.object 1) thrown,.reject 0 thrown thrown]

def forwarded (replace : Bool) : Async.Value :=
  if replace then .testError 2 else .object 0

def exhaustedLog (replace : Bool) : List Action :=
  [.create 0,.enter 0,.resolveRead false,.acquire,.next .done,
    .aggregate (.object 0) (.object 1),.reject 0 (.object 0) (forwarded replace)]

def abortLog (n : Nat) : List Action :=
  [.create 0,.enter 0,.resolveRead false,.arrayNext .live,.create 1,.enter 1,
    .throws 1 (PromiseMethod.number n) thrown,.close false,.reject 0 thrown thrown]

def outerRejected (s : State) (reason : Async.Value) : Prop :=
  s.world.tasks.lookup 0 = some (.settled (.rejected reason)) ∧
    s.world.tasks.queue = [] ∧ s.world.tasks.unhandled = [0] ∧ s.world.claimed = [0]

set_option maxRecDepth 8000 in
theorem empty_throws (settled poison : Bool) :
    ∃ s, (empty settled poison).erase {} = some (⟨0,0⟩,s) ∧
      s.actions = emptyLog poison ∧ outerRejected s thrown ∧ s.world.tasks.fresh = 1 := by
  cases settled <;> cases poison <;> exact ⟨_,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

set_option maxRecDepth 8000 in
theorem no_close (replace : Bool) :
    ∃ s, (exhausted replace).erase {} = some (⟨0,0⟩,s) ∧
      s.actions = exhaustedLog replace ∧ s.counts = ⟨1,0,5⟩ ∧
      outerRejected s (forwarded replace) ∧ s.world.tasks.fresh = 1 := by
  cases replace <;> exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

set_option maxRecDepth 8000 in
theorem live_close (n : Nat) :
    ∃ s, (aborted n).erase {} = some (⟨0,0⟩,s) ∧
      s.actions = abortLog n ∧ s.counts = ⟨0,0,6⟩ ∧
      outerRejected s thrown ∧ s.world.tasks.fresh = 2 ∧
      s.world.tasks.lookup 1 = some (.pending []) :=
  ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseCapability
