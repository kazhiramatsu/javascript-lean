import Test262AsyncPromiseCapabilityObserve

/-!
The synchronous launch and its exact pending queue are independent of all diagnostic strings and all expected counter values. No host notification can have occurred at this cut.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open PromiseMethod (Job World Segment)

def File.program (f : File) : Flow Target := do
  match f with
  | .derived => AsyncPromiseCapability.derived
  | .empty settled poison .. => observe f (← AsyncPromiseCapability.empty settled poison)
  | .exhausted replace .. => observe f (← AsyncPromiseCapability.exhausted replace)
  | .aborted n .. => observe f (← AsyncPromiseCapability.aborted n)
  | .self race .. => observe f (← selfInput race)
  | .custom .. => observe f (← customRace)

structure Ready where
  target : Target
  state : State
  deriving Repr

def File.launch (f : File) : Option Ready := do
  let (target,state) ← f.program.erase {}
  return ⟨target,state⟩

theorem launch_iff {f : File} {r : Ready} :
    f.launch = some r ↔ f.program.erase {} = some (r.target,r.state) := by
  unfold File.launch
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,ok,h⟩ := Async.bind_some h
    cases h
    exact ok
  · intro h
    rw [h]
    rfl

theorem launch_segment {f : File} {r : Ready} (h : f.launch = some r) :
    Segment {} r.state.world := (Flow.preserved (launch_iff.mp h)).1

def opportunity (f : File) : Job :=
  (.reaction ⟨1,1⟩ (f.listener.getD (.thenPair .absent .absent)),f.expected)

def schedule (f : File) : List Job :=
  match f with
  | .derived => [(passTag ⟨0,0⟩,f.expected)]
  | .custom .. => [deferred]
  | .aborted .. => [(.reaction ⟨2,2⟩ (f.listener.getD (.thenPair .absent .absent)),f.expected)]
  | _ => [opportunity f]

def File.target : File → Target
  | .custom .. => ⟨⟨1,1⟩,.promise 2⟩
  | .derived => ⟨⟨0,0⟩,.object 0⟩
  | .aborted .. => ⟨⟨0,0⟩,.promise 3⟩
  | .exhausted .. => ⟨⟨0,0⟩,.promise 2⟩
  | _ => ⟨⟨0,0⟩,.promise 1⟩

def File.log : File → List Action
  | .custom .. => [.cast 0,.observe 1 (.promise 2)]
  | .derived => [.derived true,.explicit (.object 0),.observe 0 (.object 0),.derived false]
  | .aborted n .. => abortLog n ++ [.observe 0 (.promise 3)]
  | .exhausted replace .. => exhaustedLog replace ++ [.observe 0 (.promise 2)]
  | .empty _ poison .. => emptyLog poison ++ [.observe 0 (.promise 1)]
  | .self true .. => capturedActions ++ [.observe 0 (.promise 1)]
  | .self false .. => [.explicit (.promise 0),.observe 0 (.promise 1)]

structure Prepared (f : File) (r : Ready) : Prop where
  target : r.target = f.target
  events : r.state.actions = f.log
  scheduled : r.state.world.tasks.queue = schedule f
  restored : r.state.override = false ∧ r.state.bad = false
  unhandled : r.state.world.tasks.unhandled = []
  reports : r.state.world.host.reports = []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2600000 in
theorem prepare (f : File) : ∃ r, f.launch = some r ∧ Prepared f r := by
  cases f with
  | empty settled poison =>
    cases settled <;> cases poison <;> exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  | exhausted replace => cases replace <;> exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  | self race => cases race <;> exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  | _ => exact ⟨_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseCapability
