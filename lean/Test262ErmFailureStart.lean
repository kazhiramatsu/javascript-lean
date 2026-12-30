import Test262ErmFailureThrow

/-!
From abrupt disposal through the body promise and the throwsAsync bridge.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFailure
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

structure Thrown where
  error : ObjectId
  queue : State

/-- The body awaits a rejected promise; the call of the async function
    itself returns a pending promise. These have different identities. -/
def launch (p : Program) (c : Option Captured) (body : Nat) (s : State) : Option Thrown := do
  let f ← setup p c s.world
  let i ← resolve f "stack" "disposeAsync"
  let (slot,q) := promise {s with world := f.heap}
  guard (slot = body+1)
  let (.normal entries,h) := Resources.beginDispose .async (.object i) q.world | none
  let (e,u) ← drain p f.env 3 {todo := entries} h
  let r ← settle {q with world := u} slot (.rejected (.object e))
  let t ← subscribe r slot (.dispose body)
  return ⟨e,t⟩

structure Launched (p : Program) (c : Option Captured) (body : Nat) (s : State) (t : Thrown) :
    Prop where
  calls : ∃ f i q entries h u r, setup p c s.world = some f ∧
    resolve f "stack" "disposeAsync" = some i ∧ promise {s with world := f.heap} = (body+1,q) ∧
    Resources.beginDispose .async (.object i) q.world = (.normal entries,h) ∧
    Disposed p f.env {todo := entries} h t.error u ∧
    settle {q with world := u} (body+1) (.rejected (.object t.error)) = some r ∧
    subscribe r (body+1) (.dispose body) = some t.queue

theorem launched {p c body s t} (ok : launch p c body s = some t) : Launched p c body s t := by
  obtain ⟨f,make,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,read,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,idx,tail⟩ := Assign.bind_some_iff.mp tail
  let q := (promise {s with world := f.heap}).2
  cases d : Resources.beginDispose .async (.object i) q.world with
  | mk result h =>
    change (do
      let (.normal entries,u) := Resources.beginDispose .async (.object i) q.world | none
      let (e,v) ← drain p f.env 3 {todo := entries} u
      let r ← settle {q with world := v} (promise {s with world := f.heap}).1 (.rejected (.object e))
      let w ← subscribe r (promise {s with world := f.heap}).1 (.dispose body)
      pure (Thrown.mk e w)) = some t at tail
    have slot : (promise {s with world := f.heap}).1 = body + 1 := gate.mp idx
    rw [d,slot] at tail
    cases result <;> try cases tail; done
    obtain ⟨⟨e,v⟩,run,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨r,reject,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨w,subscribe,last⟩ := Assign.bind_some_iff.mp tail
    cases last
    exact ⟨f,i,q,_,_,_,r,make,read,Prod.ext (gate.mp idx) rfl,d,drained run,reject,subscribe⟩

def rejected (slot e : Nat) (s : State) : Option State := do
  let (r,t) ← fire s (.dispose slot)
  guard (r = .rejected (.object e))
  settle t slot r

theorem body_forwards {slot e s t} (ok : rejected slot e s = some t) :
    ∃ u, fire s (.dispose slot) = some (.rejected (.object e),u) ∧
      settle u slot (.rejected (.object e)) = some t := by
  obtain ⟨⟨r,u⟩,head,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,err,done⟩ := Assign.bind_some_iff.mp tail
  cases (show r = .rejected (.object e) from gate.mp err)
  exact ⟨u,head,done⟩

def client (s : State) : ErmClosed.Caller :=
  let (checked,u) := promise s
  let (body,t) := promise u
  ⟨0,checked,body,t⟩

def four (s : State) : Option State := do
  ResourceQueue.step (← ResourceQueue.step (← ResourceQueue.step (← ResourceQueue.step s)))

theorem bridge {s t} (ok : four s = some t) :
    ∃ a b c, ResourceQueue.Executes s a ∧ ResourceQueue.Executes a b ∧
      ResourceQueue.Executes b c ∧ ResourceQueue.Executes c t := by
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,next,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,third,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨a,b,c,ResourceQueue.step_iff.mp first,ResourceQueue.step_iff.mp next,
    ResourceQueue.step_iff.mp third,ResourceQueue.step_iff.mp last⟩

def check (p : Program) (c : Option Captured) (s : State) : Option Thrown := do
  guard (load .async s.world 2 p.target = some (.object p.ctor))
  let a := client s
  guard (a.checked = 1 ∧ a.body = 2)
  let t ← launch p c a.body a.state
  let v ← ErmClosed.listen a p.ctor t.queue
  let w ← rejected a.body t.error v
  let q ← four w
  return ⟨t.error,← returned q (.complete 0)⟩

theorem checked {p c s t} (ok : check p c s = some t) :
    Reads .async s.world 2 p.target (.object p.ctor) ∧ (client s).checked = 1 ∧
    (client s).body = 2 ∧ ∃ a v w q,
      Launched p c (client s).body (client s).state a ∧ t.error = a.error ∧
      ErmClosed.listen (client s) p.ctor a.queue = some v ∧
      rejected (client s).body a.error v = some w ∧ four w = some q ∧
      fire q (.complete 0) = some (success,t.queue) := by
  obtain ⟨_,ctor,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ids,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨a,body,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,helper,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,failed,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨q,jobs,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨u,ready,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨load_iff.mp (gate.mp ctor),(gate.mp ids).1,(gate.mp ids).2,a,v,w,q,
    launched body,rfl,helper,failed,jobs,ErmState.fulfilled ready⟩

end JsProof.Test262.ErmFailure
