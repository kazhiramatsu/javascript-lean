import Test262ResourceEffectAwait

/-! Job selection is FIFO. Every resumption must consume the active disposal cursor. We accept only a final observation without unhandled rejections or pending continuations. -/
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
open ResourceQueue (State Task promise settle subscribe handler)
open Resources (Cursor Pending)

def target : Task → Option Nat
  | .dispose i => some i
  | _ => none

def follow (env : Env) (s : State) (saved : Option (Nat × Cursor))
    (task : Task) (r : Async.Outcome) : Option Machine := do
  match target task with
  | none => return ⟨← ResourceQueue.dispatch s r task,saved⟩
  | some id =>
    let (out,c) ← saved
    guard (id = out)
    let result ← unpack r
    let (rest,h) := Resources.continueWith 39 c result true s.world
    advance env out 32 rest {s with world := h}

inductive Reaction (env : Env) (s : State) :
    Option (Nat × Cursor) → Task → Async.Outcome → Machine → Prop where
  | ordinary : target task = none → ResourceQueue.dispatch s r task = some t →
      Reaction env s saved task r ⟨t,saved⟩
  | resume : unpack r = some v → Resources.continueWith 39 c v true s.world = (next,h) →
      Segment env out next {s with world := h} m → Reaction env s (some (out,c)) (.dispose out) r m

theorem followed {env s saved task r t} (ok : follow env s saved task r = some t) :
    Reaction env s saved task r t := by
  cases ty : target task with
  | none =>
    rw [follow,ty] at ok
    obtain ⟨q,exec,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact .ordinary ty exec
  | some id =>
    rw [follow,ty] at ok
    obtain ⟨⟨out,c⟩,cursor,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp tail
    have eq : id = out := by by_cases h : id = out; exact h; simp [guard,h] at same
    subst id saved
    have hit : task = .dispose out := by cases task <;> cases ty; rfl
    subst task
    obtain ⟨a,value,last⟩ := Assign.bind_some_iff.mp rest
    exact .resume value (Prod.ext rfl rfl) (segment last)

def pop (s : State) (tail : List (Nat × Async.Outcome)) (task : Task) : State :=
  {s.save {s.jobs with queue := tail} with executed := s.executed ++ [task]}

def tick (env : Env) (s : Machine) : Option Machine := do
  let (ix,r) :: tail := s.queue.jobs.queue | none
  let task ← handler s.queue.handlers ix
  follow env (pop s.queue tail task) s.suspended task r

inductive Step (env : Env) (s t : Machine) : Prop where
  | head : s.queue.jobs.queue = (ix,r) :: tail → handler s.queue.handlers ix = some task →
      Reaction env (pop s.queue tail task) s.suspended task r t → Step env s t

theorem head {env s t} (ok : tick env s = some t) : Step env s t := by
  cases q : s.queue.jobs.queue with
  | nil => rw [tick,q] at ok; cases ok
  | cons a tail =>
    obtain ⟨ix,r⟩ := a
    rw [tick,q] at ok
    obtain ⟨k,f,last⟩ := Assign.bind_some_iff.mp ok
    exact .head q f (followed last)

def terminal (s : Machine) : Bool :=
  s.suspended.isNone && s.queue.finished.isSome && s.queue.jobs.unhandled.isEmpty

def drain (env : Env) : Nat → Machine → Option State
  | 0,_ => none
  | n+1,s =>
    if s.queue.jobs.queue.isEmpty then (if terminal s then some s.queue else none)
    else (tick env s).bind (drain env n)

inductive Trace (env : Env) : Machine → State → Prop where
  | empty : s.jobs.queue = [] → s.jobs.unhandled = [] → s.finished = some r →
      Trace env ⟨s,none⟩ s
  | next : Step env s u → Trace env u t → Trace env s t

theorem drained {env n s t} (ok : drain env n s = some t) : Trace env s t := by
  induction n generalizing s with
  | zero => cases ok
  | succ n ih =>
    cases q : s.queue.jobs.queue with
    | nil =>
      obtain ⟨a,p⟩ := s
      change a.jobs.queue = [] at q
      simp only [drain,q,List.isEmpty_nil,ite_true,terminal] at ok
      cases p <;> cases u : a.jobs.unhandled <;> cases v : a.finished <;>
        simp [u,v] at ok
      cases ok
      exact .empty q u v
    | cons a rest =>
      rw [drain,q] at ok
      obtain ⟨u,one,last⟩ := Assign.bind_some_iff.mp ok
      exact .next (head one) (ih last)

end Jobs

end JsProof.Test262.ResourceEffect
