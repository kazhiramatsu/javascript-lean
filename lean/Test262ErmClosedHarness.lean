import Test262ErmClosedAttempt

/-!
Promise bridge for the pinned asyncHelpers.js. The ignored promise returned by asyncTest's final .then is projected out.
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

/-- Order of implicit promise creation in asyncTest(async function() {
    await assert.throwsAsync(C, () => body(), msg) }). -/
structure Caller where
  test : Nat
  checked : Nat
  body : Nat
  state : State

def caller (h : World) : Caller :=
  let (test,s) := promise {world := h}
  let (request,s) := promise s
  let (body,s) := promise s
  ⟨test,request,body,s⟩

/-- The body is still pending. A two-stage .then bridge retains the
    thrown error object. Resolution of the outer promise with a promise
    schedules an adoption job, even before that promise is fulfilled. -/
def listen (c : Caller) (ctor : ObjectId) (s : State) : Option State := do
  let (bridge,s) := promise s
  let (_,s) ← thenDo s c.body (.forward bridge)
  let (checked,s) ← thenDo s bridge (.checkType ctor)
  let s := ResourceReject.enqueue s (.adopt checked c.checked)
  let s ← subscribe s c.checked (.complete c.test)
  subscribe s c.test .observe

theorem listening {c ctor s t} (ok : listen c ctor s = some t) :
    ∃ i a j b k u v, promise s = (i,a) ∧ thenDo a c.body (.forward i) = some (j,b) ∧
      thenDo b i (.checkType ctor) = some (k,u) ∧
      subscribe (ResourceReject.enqueue u (.adopt k c.checked)) c.checked (.complete c.test) =
        some v ∧ subscribe v c.test .observe = some t := by
  obtain ⟨⟨j,b⟩,forward,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨k,u⟩,check,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,done,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,j,b,k,u,v,rfl,forward,check,done,last⟩

/-- The suspended body may run only as the first queued reaction, on
    successful fulfillment with undefined. This tag is consumed here
    and cannot be bypassed by the generic task dispatcher. -/
def awake (body : Nat) (s : State) : Option State := do
  let (ix,r) :: tail := s.jobs.queue | none
  guard (r = success)
  guard (ResourceQueue.handler s.handlers ix = some (.dispose body))
  return {s.save {s.jobs with queue := tail} with executed := s.executed ++ [.dispose body]}

theorem resumed {body s t} (ok : awake body s = some t) :
    ∃ ix tail, s.jobs.queue = (ix,success) :: tail ∧
      ResourceQueue.handler s.handlers ix = some (.dispose body) ∧ t.jobs.queue = tail ∧
      t.executed = s.executed ++ [.dispose body] := by
  cases order : s.jobs.queue with
  | nil => rw [awake,order] at ok; cases ok
  | cons head tail =>
    obtain ⟨ix,r⟩ := head
    rw [awake,order] at ok
    obtain ⟨_,good,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    cases gate.mp good
    exact ⟨_,_,rfl,gate.mp hit,rfl,rfl⟩

/-- Pinned asyncHelpers.js checks the error constructor, not the string
    name. A fulfilled body or a foreign constructor cannot get through. -/
theorem checker {s t : State} {r : Async.Outcome} {ctor id} :
    ResourceQueue.dispatch s r (.checkType ctor id) = some t ↔
    ∃ i, r = .rejected (.object i) ∧ Reads .async s.world i "constructor" (.object ctor) ∧
      settle s id = some t := by
  cases r with
  | fulfilled _ =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | rejected v =>
    cases v with
    | object e =>
      constructor
      · intro ok
        obtain ⟨_,test,pass⟩ := Assign.bind_some_iff.mp ok
        exact ⟨e,rfl,load_iff.mp (gate.mp test),pass⟩
      · rintro ⟨i,eq,hit,settled⟩
        cases eq
        exact Assign.bind_some_iff.mpr ⟨(),gate.mpr (load_iff.mpr hit),settled⟩
    | _ =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad,_⟩; cases bad

end JsProof.Test262.ErmClosed
