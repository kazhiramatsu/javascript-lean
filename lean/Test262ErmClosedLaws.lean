import Test262ErmClosedRun

/-!
Successful replay retains the environment, disposal, continuation, heap, rejection and FIFO trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmClosed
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

structure Prepared (op : Op) (p : Pending) : Prop where
  global : Reads .async root.state.world 2 "ReferenceError" (.object 21)
  stages : ∃ init f ticket m q,
    ErmLocal.frame .async op.names root.state.world = some init ∧
    ResourceEffect.Trace op.setup init f ∧ p.env = f.env ∧
    ResourceEffect.Jobs.Started f.env (ResourceEffect.Jobs.seed f.heap) "stack" ticket m ∧
    m.suspended = none ∧ ticket.out = 3 ∧ m.queue.jobs.lookup ticket.out = some (.settled success) ∧
    subscribe m.queue ticket.out (.dispose root.body) = some q ∧ listen root 21 q = some p.state

theorem prepared {op p} (ok : start op = some p) : Prepared op p := by
  obtain ⟨f,localOk,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨ticket,m⟩,began,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,free,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,id,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,closed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,sub,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,listener,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨init,setup,trace⟩ := ErmLocal.local_trace localOk
  have clear : m.suspended = none := by
    have eq := gate.mp free
    cases tag : m.suspended with
    | none => rfl
    | some _ => rw [tag] at eq; cases eq
  exact ⟨load_iff.mp (by rfl),init,f,ticket,m,q,setup,trace,rfl,
    ResourceEffect.Jobs.started began,clear,gate.mp id,outcome_iff.mp (gate.mp closed),sub,listener⟩

structure Completed (op : Op) (p : Pending) (b : State) : Prop where
  stages : ∃ t h e u a, awake root.body p.state = some t ∧ Failed op ⟨p.env,t.world⟩ h ∧
    ResourcePromise.makeError 13 h = (e,u) ∧ Brand h e u ∧
    Reads .async u e "constructor" (.object 21) ∧
    settle {t with world := u} root.body (.rejected (.object e)) = some a ∧
    ResourceQueue.Drained a b ∧ Post e b

theorem completed {op p b} (ok : finish op p = some b) : Completed op p b := by
  obtain ⟨t,next,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨h,bad,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,own,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,rejection,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,drain,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,post,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have err := gate.mp own
  exact ⟨t,h,_,_,a,next,failed bad,rfl,err,load_iff.mp err.2.2.2,rejection,
    ResourceQueue.drained drain,gate.mp post⟩

def Runs (op : Op) : Prop :=
  ∃ p b, start op = some p ∧ Prepared op p ∧ finish op p = some b ∧ Completed op p b

def approved (op : Op) : Bool := (run op).isSome

theorem approved_iff {op} : approved op = true ↔ Runs op := by
  constructor
  · intro valid
    cases h : run op with
    | none => rw [approved,h] at valid; cases valid
    | some b =>
      obtain ⟨p,began,ended⟩ := Assign.bind_some_iff.mp h
      exact ⟨p,b,began,prepared began,ended,completed ended⟩
  · rintro ⟨p,b,began,_,ended,_⟩
    have h : run op = some b := Assign.bind_some_iff.mpr ⟨p,began,ended⟩
    rw [approved,h]; rfl

theorem Runs.done {op} (ok : Runs op) :
    ∃ b, run op = some b ∧ b.finished = some success ∧ b.executed = schedule ∧
      b.jobs.queue = [] ∧ b.jobs.unhandled = [] := by
  obtain ⟨p,b,left,_,right,c⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,post⟩ := c.stages
  obtain ⟨_,_,_,_,_,order,done,_,queue,handled⟩ := post
  exact ⟨b,Assign.bind_some_iff.mpr ⟨p,left,right⟩,done,order,queue,handled⟩

end JsProof.Test262.ErmClosed
