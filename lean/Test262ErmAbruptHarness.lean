import Test262ErmAbruptLaws

/-!
Assert.throwsAsync compares the error constructor in the original realm. Adoption can interleave with an in-flight disposal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)

def Delay.bridge : Delay → Nat
  | .now => 3
  | .once => 4
  | .later _ => 5

def Delay.order (d : Delay) (ctor : ObjectId) : List Task :=
  let b := d.bridge
  let forward := Task.forward b (b+1)
  let adopt := Task.adopt (b+2) 1
  let before := match d with
    | .now => [forward,adopt]
    | .once => [.dispose 2,adopt,forward]
    | .later _ => [.relay 3,adopt,.dispose 2,forward]
  before ++ [.checkType ctor (b+2),.forward 1 (b+3),.complete 0]

def three (s : State) : Option State := do
  ResourceQueue.step (← ResourceQueue.step (← ResourceQueue.step s))

def continueJobs (w : Wave) (s : State) : Option State :=
  match w.delay with
  | .later _ => three s
  | _ => ErmFailure.four s

def receipt (s : State) (i : Nat) := ErmClosed.outcome (s.jobs.lookup i)

def Checked (d : Delay) (ctor : ObjectId) (e : ObjectId) (s : State) : Prop :=
  s.executed = d.order ctor ∧ s.jobs.fresh = d.bridge+4 ∧
    receipt s 1 = some success ∧ receipt s 2 = ErmFailure.failure e ∧
    receipt s d.bridge = ErmFailure.failure e ∧
    receipt s (d.bridge+1) = some success ∧ receipt s (d.bridge+2) = some success ∧
    receipt s (d.bridge+3) = some success ∧
    load .async s.world e "constructor" = some (.object ctor) ∧
    s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧ s.finished = none

instance (d : Delay) (ctor e : ObjectId) (s : State) : Decidable (Checked d ctor e s) := by
  unfold Checked
  infer_instance

def handle (ctor : ObjectId) (caller : ErmClosed.Caller) (w : Wave) :
    Option ErmFailure.Thrown := do
  guard (caller.body = 2 ∧ caller.checked = 1)
  let q ← ErmClosed.listen caller ctor w.state
  let t ← finish true caller.body w.resume q
  let u ← continueJobs w t
  let v ← returned u (.complete 0)
  let some (.rejected (.object i)) := receipt v 2 | none
  guard (Checked w.delay ctor i v)
  pure ⟨i,v⟩

structure Handled (ctor : ObjectId) (c : ErmClosed.Caller) (w : Wave) (out : ErmFailure.Thrown) :
    Prop where
  reactions : c.body = 2 ∧ c.checked = 1 ∧ ∃ q t u,
    ErmClosed.listen c ctor w.state = some q ∧ finish true c.body w.resume q = some t ∧
    continueJobs w t = some u ∧ fire u (.complete 0) = some (success,out.queue) ∧
    Checked w.delay ctor out.error out.queue

theorem handled {ctor c w out} (ok : handle ctor c w = some out) : Handled ctor c w out := by
  obtain ⟨_,ids,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,listened,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨t,finished,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨u,jobs,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,done,tail⟩ := Assign.bind_some_iff.mp tail
  cases eq : receipt v 2 with
  | none => rw [eq] at tail; cases tail
  | some r =>
    rw [eq] at tail
    cases r with
    | fulfilled _ => cases tail
    | rejected e =>
      cases e <;> try cases tail; done
      obtain ⟨_,post,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact ⟨(gate.mp ids).1,(gate.mp ids).2,q,t,u,listened,finished,jobs,
        ErmState.fulfilled done,gate.mp post⟩

theorem delayed_jobs (msg : Text) (ctor : ObjectId) :
    (Delay.later msg).order ctor =
      [.relay 3,.adopt 7 1,.dispose 2,.forward 5 6,.checkType ctor 7,.forward 1 8,.complete 0] :=
  rfl

def Clean (s : State) : Prop :=
  s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧ s.finished = some success ∧
    receipt s 0 = some success

instance (s : State) : Decidable (Clean s) := by
  unfold Clean
  infer_instance

def done (s : State) : Option State := do
  let t ← settle s 0
  let u ← ResourceQueue.step t
  guard (Clean u)
  pure u

theorem completed {s t} (ok : done s = some t) :
    ∃ u, settle s 0 = some u ∧ ResourceQueue.Executes u t ∧ Clean t := by
  obtain ⟨u,finish,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,step,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,inspect,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨u,finish,ResourceQueue.step_iff.mp step,gate.mp inspect⟩

end JsProof.Test262.ErmAbrupt
