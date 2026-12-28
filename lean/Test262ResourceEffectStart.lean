import Test262ResourceEffectRunner

/-! Preallocate the promise before clearing the stack. Starting a second disposal with no remaining entries cannot replace the first call’s suspended continuation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResourceEffect
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

namespace Jobs
open ResourceQueue (State promise settle subscribe thenDo)
open Resources (Entry Pending)

structure Ticket where
  handle : ObjectId
  out : Nat

def enter (env : Env) (out : Nat) (entries : List Entry) (s : Machine) : Option Machine := do
  if entries.isEmpty then
    return {s with queue := ← settle s.queue out}
  guard s.suspended.isNone
  advance env out 32 {todo := entries} s.queue

def begin (env : Env) (s : Machine) (name : String) : Option (Ticket × Machine) := do
  guard (env.family = .async)
  let i ← resolve ⟨env,s.queue.world⟩ name "disposeAsync"
  let (handle,h) := ResourcePromise.fresh 11 s.queue.world
  let (.normal entries,u) := Resources.beginDispose .async (.object i) h | none
  let out := s.queue.jobs.fresh
  let m ← enter env out entries {s with queue := {s.queue with world := u}}
  return (⟨handle,out⟩,m)

theorem repeated {env out s t} (ok : enter env out [] s = some t) :
    t.suspended = s.suspended ∧ settle s.queue out = some t.queue := by
  obtain ⟨a,done,last⟩ := Assign.bind_some_iff.mp ok
  cases last
  exact ⟨rfl,done⟩

inductive Entered (env : Env) (out : Nat) (s : Machine) : List Entry → Machine → Prop where
  | empty : settle s.queue out = some q → Entered env out s [] ⟨q,s.suspended⟩
  | work : s.suspended = none → Segment env out {todo := a :: entries} s.queue m →
      Entered env out s (a :: entries) m

theorem entered {env out entries s t} (ok : enter env out entries s = some t) :
    Entered env out s entries t := by
  cases entries with
  | nil =>
    obtain ⟨a,done,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .empty done
  | cons a entries =>
    obtain ⟨_,free,tail⟩ := Assign.bind_some_iff.mp ok
    cases eq : s.suspended with
    | none => exact .work eq (segment tail)
    | some _ => rw [eq] at free; cases free

inductive Started (env : Env) (s : Machine) (name : String) : Ticket → Machine → Prop where
  | call : env.family = .async → resolve ⟨env,s.queue.world⟩ name "disposeAsync" = some i →
      ResourcePromise.fresh 11 s.queue.world = (handle,h) →
      Resources.beginDispose .async (.object i) h = (.normal entries,u) →
      Entered env s.queue.jobs.fresh {s with queue := {s.queue with world := u}} entries t →
      Started env s name ⟨handle,s.queue.jobs.fresh⟩ t

theorem started {env s name ticket t} (ok : begin env s name = some (ticket,t)) :
    Started env s name ticket t := by
  obtain ⟨_,k,rest⟩ := Assign.bind_some_iff.mp ok
  have kind : env.family = .async := by
    by_cases h : env.family = .async
    · exact h
    · simp [guard,h] at k
  obtain ⟨i,method,tail⟩ := Assign.bind_some_iff.mp rest
  cases alloc : ResourcePromise.fresh 11 s.queue.world with
  | mk handle h =>
    rw [alloc] at tail
    cases take : Resources.beginDispose .async (.object i) h with
    | mk c u =>
      simp only [take] at tail
      cases c <;> try cases tail
      obtain ⟨m,exec,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact .call kind method alloc take (entered exec)

def seed (h : World) : Machine := {queue := {world := h}}

def observe (env : Env) (m : Machine) (out : Nat) : Option State := do
  let q ← subscribe m.queue out .observe
  drain env 64 {m with queue := q}

def close (f : Frame) (x : String) : Option (Pending V × World) := do
  let (ticket,m) ← begin f.env (seed f.heap) x
  let s ← observe f.env m ticket.out
  let r ← unpack (← s.finished)
  return (r,s.world)

theorem closed {f x result u} (ok : close f x = some (result,u)) :
    ∃ ticket m q s r, Started f.env (seed f.heap) x ticket m ∧
      subscribe m.queue ticket.out .observe = some q ∧
      Trace f.env {m with queue := q} s ∧ s.finished = some r ∧
      unpack r = some result ∧ s.world = u := by
  obtain ⟨⟨ticket,m⟩,start,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,listen,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨q,sub,run⟩ := Assign.bind_some_iff.mp listen
  obtain ⟨r,done,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,found,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  exact ⟨ticket,m,q,s,r,started start,sub,drained run,done,found,rfl⟩

end Jobs

end JsProof.Test262.ResourceEffect
