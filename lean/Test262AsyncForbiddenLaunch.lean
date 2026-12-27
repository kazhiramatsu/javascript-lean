import Test262AsyncForbiddenSyntax
import Test262AsyncForbiddenJobs

/-!
An async generator suspends before executing its body. A function runs
on invocation. Both settle one native promise from the body outcome.
The two reactions observe the committed counter. No other job can change it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Classes.Restricted (Own)
open Values

inductive Phase where
  | suspendedStart | executing | completed
  deriving Repr, DecidableEq

structure Frame where
  phase : Phase
  count : Nat
  deriving Repr, DecidableEq

def Program.callFrame (p : Program) : Option Frame :=
  if p.call.receiver = p.target.receiver then
    some ⟨if p.target.generator then .suspendedStart else .executing,p.initial⟩
  else none

def activate : Bool → Frame → Option Frame
  | true,⟨.suspendedStart,n⟩ => some ⟨.executing,n⟩
  | false,⟨.executing,n⟩ => some ⟨.executing,n⟩
  | _,_ => none

def Program.bodyOK (p : Program) (h : Own) : Bool := (p.observation h).ok

/-- A failed assertion leaves the preceding descriptor effects in place
    and skips the increment. No yield or await intervenes in this body. -/
def Program.after (p : Program) (h : Own) : Frame :=
  ⟨.completed,if p.bodyOK h then p.initial + 1 else p.initial⟩

def compare (actual expected : Nat) :=
  Harness.same (.number (.ofNat actual)) (.number (.ofNat expected))

def Program.compared (p : Program) (h : Own) :=
  compare (p.after h).count p.final

def Program.launch (p : Program) (h : Own) : Option (Frame × Observation × World) := do
  let atCall ← p.callFrame
  let ⟨.executing,n⟩ ← activate p.call.next atCall | none
  let obs := p.observation h
  let endFrame : Frame := ⟨.completed,if obs.ok then n+1 else n⟩
  let tasks ← scheduled p.target.generator obs.ok
  return (endFrame,obs,⟨tasks,[]⟩)

def Program.run (p : Program) (h : Own) (fuel : Nat) :
    Option (Frame × Observation × World) := do
  let (f,o,w) ← p.launch h
  let out ← (machine (compare f.count p.final)).run w fuel
  pure (f,o,out)

def Program.done (p : Program) (h : Own) :=
  closed p.target.generator (p.bodyOK h) (p.compared h)

structure Safe (p : Program) : Prop where
  bindings : p.scoped = true
  receiver : p.call.receiver = p.target.receiver
  kind : p.call.next = p.target.generator
  bound : p.initial < 9007199254740991
  expected : p.final ≤ 2^53

variable {p : Program} {h : Own}

theorem safe (ok : p.safe = true) : Safe p := by
  rw [Program.safe,Program.enters,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨scope,a,b⟩,size⟩ := ok
  exact ⟨scope,of_decide_eq_true a,of_decide_eq_true b,
    (of_decide_eq_true size).1,(of_decide_eq_true size).2⟩

theorem Verified.safe (v : Verified p h) : Safe p :=
  ⟨v.scope,v.select,v.resume,v.exactRange,by
    rw [← v.count]
    exact Nat.le_trans v.exactRange (by decide : 9007199254740991 ≤ 2^53)⟩

theorem Safe.entry (ok : Safe p) :
    p.callFrame =
      some ⟨if p.target.generator then .suspendedStart else .executing,p.initial⟩ ∧
    (p.callFrame >>= activate p.call.next) = some ⟨.executing,p.initial⟩ := by
  rw [Program.callFrame,ite_eq_left ok.receiver,ok.kind]
  cases p.target.generator <;> exact ⟨rfl,rfl⟩

theorem Safe.launched (ok : Safe p) (h : Own) :
    p.launch h = some (p.after h,p.observation h,opened p.target.generator (p.bodyOK h)) := by
  have scheduledOK := (registration p.target.generator (p.bodyOK h)).1
  unfold Program.launch
  rw [ok.entry.1]
  have activateOK : activate p.call.next
      ⟨if p.target.generator then .suspendedStart else .executing,p.initial⟩ =
        some ⟨.executing,p.initial⟩ := by
    rw [ok.kind]
    cases p.target.generator <;> rfl
  dsimp only [Option.bind_eq_bind, Option.bind]
  rw [activateOK]
  change (scheduled p.target.generator (p.bodyOK h) >>= _) = _
  rw [scheduledOK]
  rfl

theorem Safe.executed (ok : Safe p) (h : Own) (fuel : Nat) :
    p.run h fuel = some (p.after h,p.observation h,p.done h) ↔ 2 ≤ fuel := by
  let g := p.target.generator
  let body := p.bodyOK h
  let cmp := p.compared h
  rw [Program.run,ok.launched h]
  change ((machine cmp).run (opened g body) fuel >>= fun w =>
    some (p.after h,p.observation h,w)) = _ ↔ _
  constructor
  · intro run
    cases step : (machine cmp).run (opened g body) fuel with
    | none => rw [step] at run; cases run
    | some out => exact (budget g body cmp fuel).mp ⟨out,step⟩
  · intro enough
    obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le enough
    rw [eq]
    change ((machine cmp).run (opened g body) ((history g body cmp).length + extra) >>= _) = _
    rw [(reactions g body cmp).replay]
    rfl

theorem comparison_iff {actual expected : Nat} (a : actual ≤ 2^53) (b : expected ≤ 2^53) :
    compare actual expected = true ↔ actual = expected := by
  rw [compare,Harness.same_iff]
  exact ⟨fun same => Number.natural_injective a b (Datum.number.inj same),fun same => by rw [same]⟩

theorem Safe.accepted_iff (scope : Safe p) (h : Own) :
    Async.Accepted .normal (p.done h).observed ↔ Verified p h := by
  rw [Program.done,accepted]
  have exactRange : p.initial+1 ≤ 2^53 :=
    Nat.le_trans scope.bound (by decide : 9007199254740991 ≤ 2^53)
  constructor
  · rintro ⟨body,cmp⟩
    rw [Program.compared,Program.after,body,ite_eq_left rfl] at cmp
    exact ⟨scope.bindings,scope.receiver,scope.kind,scope.bound,
      (Observation.ok_iff _).mp body,(comparison_iff exactRange scope.expected).mp cmp⟩
  · intro proof
    have body : p.bodyOK h = true := (Observation.ok_iff _).mpr proof.body
    refine ⟨body,?_⟩
    rw [Program.compared,Program.after,body,ite_eq_left rfl]
    exact (comparison_iff exactRange scope.expected).mpr proof.count

end JsProof.Test262.AsyncForbidden
