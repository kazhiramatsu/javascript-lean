import Test262GeneratorMethodCorrect

/-!
GeneratorResume ignores the first value, gives later values to the
saved continuation, and remains completed for all subsequent requests.
The caller installs the executing state before the first reduction.
A nested next on that very iterator throws without restarting the body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMethod
open Values Objects

def resume (h : Memory) (sent : V) : Status → Option Boundary
  | .suspendedStart frame => drive 256 ⟨h,frame,[]⟩
  | .suspendedYield frame ps => drive 256 ⟨h,frame.push sent,ps⟩
  | .completed => some ⟨h,.completed,.normal ⟨.undef,true⟩⟩
  | .executing => some ⟨h,.executing,.typeError⟩

inductive Resumed (h : Memory) (sent : V) : Status → Boundary → Prop where
  | start : Journey ⟨h,f,[]⟩ r → Resumed h sent (.suspendedStart f) r
  | proceed : Journey ⟨h,f.push sent,ps⟩ r → Resumed h sent (.suspendedYield f ps) r
  | completed : Resumed h sent .completed ⟨h,.completed,.normal ⟨.undef,true⟩⟩
  | executing : Resumed h sent .executing ⟨h,.executing,.typeError⟩

theorem resume_sound {h sent state r} (ok : resume h sent state = some r) :
    Resumed h sent state r := by
  cases state with
  | suspendedStart => exact .start (drive_sound ok)
  | suspendedYield => exact .proceed (drive_sound ok)
  | completed => cases ok; exact .completed
  | executing => cases ok; exact .executing

def Origin.resolve (h : Memory) : Origin → Option Status
  | .direct c => c.start h
  | .variable x => h.iterator x

def Origin.mark (h : Memory) (s : Status) : Origin → Memory
  | .direct _ => h
  | .variable x => h.install x (.iterator s)

def Status.available : Status → Bool
  | .executing => false
  | _ => true

structure Delivery where
  argument : V
  result : Completion
  memory : Memory
  deriving Repr

def Next.invoke (h : Memory) (n : Next) : Option Delivery := do
  let state ← n.receiver.resolve h
  guard state.available
  let v ← n.sent.eval h
  let r ← resume (n.receiver.mark h .executing) v state
  return ⟨v,r.result,n.receiver.mark r.memory r.state⟩

inductive Invoked (h : Memory) (n : Next) : Delivery → Prop where
  | delivered {s v r} :
    n.receiver.resolve h = some s → s.available = true → n.sent.eval h = some v →
    Resumed (n.receiver.mark h .executing) v s r →
    Invoked h n ⟨v,r.result,n.receiver.mark r.memory r.state⟩

theorem Next.invoked {h n result} (ok : Next.invoke h n = some result) : Invoked h n result := by
  rw [Next.invoke] at ok
  obtain ⟨_,state,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,valid,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,sent,ok⟩ := Defaults.splitBind ok
  obtain ⟨_,ran,ok⟩ := Defaults.splitBind ok
  cases ok
  exact .delivered state (allowed valid) sent (resume_sound ran)

inductive Terminal : Boundary → Prop where
  | pause : Terminal ⟨h,.suspendedYield f ps,.normal ⟨v,false⟩⟩
  | completed : Terminal ⟨h,.completed,.normal ⟨v,true⟩⟩
  | reentrant : Memory.iterator h x = some .executing →
      Terminal ⟨h,.completed,.typeError⟩

theorem left {h v ps r} (ok : leave h v ps = .exit r) : Terminal r := by
  cases ps <;> cases ok
  exact .completed

theorem Fire.terminal {h f ps op m r} (step : Fire h f ps op m) (exit : m = .exit r) :
    Terminal r := by
  cases step with
  | finish => exact left exit
  | pause => cases exit; exact .pause
  | reenter _ busy => cases exit; exact .reentrant busy
  | _ => cases exit

theorem Tick.terminal {s m r} (step : Tick s m) (exit : m = .exit r) : Terminal r := by
  cases step with
  | falloff => exact left exit
  | run _ fired => exact fired.terminal exit

theorem Journey.terminal {s r} (steps : Journey s r) : Terminal r := by
  induction steps with
  | stop tick => exact tick.terminal rfl
  | step _ _ ih => exact ih

theorem Resumed.terminal {h v s r} (steps : Resumed h v s r) (ready : s.available = true) :
    Terminal r := by
  cases steps with
  | start run | proceed run => exact run.terminal
  | completed => exact .completed
  | executing => cases ready

theorem Invoked.error {h n r} (step : Invoked h n r) (bad : r.result = .typeError) :
    ∃ a x, Memory.iterator a x = some .executing ∧ r.memory = n.receiver.mark a .completed := by
  cases step with
  | delivered _ ready _ resumed =>
    cases resumed.terminal ready with
    | reentrant hit => exact ⟨_,_,hit,rfl⟩
    | _ => cases bad
end JsProof.Test262.GeneratorMethod
