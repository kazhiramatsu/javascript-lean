import Test262ErmOrderStart

/-!
Each entry in the proposed schedule must be the actual next FIFO job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmOrder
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

abbrev Saved := Option (Nat × Cursor)

def resume (env : Env) (s : State) (saved : Saved) (out : Nat) (r : Async.Outcome) :
    Option Machine := do
  let (target,c) ← saved
  guard (target = out)
  let v ← unpack r
  let (cursor,h) := Resources.continueWith 39 c v true s.world
  advance env out cursor {s with world := h}

theorem resumed {env s saved out r m} (ok : resume env s saved out r = some m) :
    ∃ c v cursor h, saved = some (out,c) ∧ unpack r = some v ∧
      Resources.continueWith 39 c v true s.world = (cursor,h) ∧
      Segment env out cursor {s with world := h} m := by
  obtain ⟨⟨target,c⟩,entry,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,answer,work⟩ := Assign.bind_some_iff.mp rest
  cases gate.mp same
  exact ⟨c,v,_,_,entry,answer,Prod.ext rfl rfl,segment work⟩

def nextClose (a : Action) (env : Env) (s : State) (r : Async.Outcome) : Option State := do
  guard (r = success)
  let .twice true expected .. := a | none
  let (slot,t) ← again env s "newStack" expected
  subscribe t slot (.complete 1)

theorem moved {a env s r t} (ok : nextClose a env s r = some t) :
    r = success ∧ ∃ expected x y slot u, a = .twice true expected x y ∧
      again env s "newStack" expected = some (slot,u) ∧ subscribe u slot (.complete 1) = some t := by
  obtain ⟨_,done,rest⟩ := Assign.bind_some_iff.mp ok
  cases a <;> try cases rest; done
  rename_i move expected x y
  cases move <;> try cases rest; done
  obtain ⟨⟨slot,u⟩,check,sub⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp done,expected,x,y,slot,u,rfl,check,sub⟩

/-- This is the sole point at which the client compares the array.
    In particular do not move this check after the first disposeAsync
    promise settles if the client never awaited it. -/
def timing (a : Action) (s : State) : Bool :=
  match a,s.jobs.lookup 2 with
  | .twice false ..,some (.pending []) => true
  | .twice false ..,_ => false
  | _,some (.settled r) => decide (r = success)
  | _,_ => false

def verify (p : Program) (env : Env) (s : State) (r : Async.Outcome) : Option State := do
  guard (r = success)
  guard (timing p.action s)
  let f ← ResourceEffect.compare ⟨env,s.world⟩ false "disposed" p.expectedLog
  settle {s with world := f.heap} 0

theorem verifiedLog {p env s r t} (ok : verify p env s r = some t) :
    r = success ∧ timing p.action s = true ∧ ∃ f, ResourceEffect.compare ⟨env,s.world⟩ false "disposed" p.expectedLog = some f ∧
      settle {s with world := f.heap} 0 = some t := by
  obtain ⟨_,good,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,whenOk,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨f,seen,post⟩ := Assign.bind_some_iff.mp rest
  exact ⟨gate.mp good,gate.mp whenOk,f,seen,post⟩

def react (p : Program) (env : Env) (s : State) (saved : Saved) (r : Async.Outcome) :
    Task → Option Machine
  | .dispose out => resume env s saved out r
  | .relay 1 => do return ⟨← nextClose p.action env s r,saved⟩
  | .complete 0 => do return ⟨← verify p env s r,saved⟩
  | .complete 1 => do return ⟨← ResourceQueue.dispatch s r (.complete 1),saved⟩
  | .observe => do return ⟨← ResourceQueue.dispatch s r .observe,saved⟩
  | _ => none

def step (p : Program) (env : Env) (m : Machine) (task : Task) : Option Machine := do
  let (ix,r) :: tail := m.queue.jobs.queue | none
  guard (ResourceQueue.handler m.queue.handlers ix = some task)
  react p env (pop m.queue tail task) m.suspended r task

inductive Step (p : Program) (env : Env) (m : Machine) (task : Task) (n : Machine) : Prop where
  | head : m.queue.jobs.queue = (ix,r) :: tail → ResourceQueue.handler m.queue.handlers ix = some task →
      react p env (pop m.queue tail task) m.suspended r task = some n → Step p env m task n

theorem step_iff {p env m task n} : step p env m task = some n ↔ Step p env m task n := by
  constructor
  · intro ok
    cases order : m.queue.jobs.queue with
    | nil => rw [step,order] at ok; cases ok
    | cons first tail =>
      obtain ⟨i,r⟩ := first
      rw [step,order] at ok
      obtain ⟨_,hit,run⟩ := Assign.bind_some_iff.mp ok
      exact .head order (gate.mp hit) run
  · rintro ⟨order,hit,run⟩
    rw [step,order]
    exact Assign.bind_some_iff.mpr ⟨(),gate.mpr hit,run⟩

def drain (p : Program) (env : Env) : List Task → Machine → Option Machine
  | [],m => some m
  | task :: rest,m => do drain p env rest (← step p env m task)

inductive Trace (p : Program) (env : Env) : List Task → Machine → Machine → Prop where
  | nil : Trace p env [] m m
  | cons : Step p env m task n → Trace p env rest n z → Trace p env (task :: rest) m z

theorem trace_iff {p env tasks m n} : drain p env tasks m = some n ↔ Trace p env tasks m n := by
  induction tasks generalizing m with
  | nil => exact ⟨by intro h; cases h; exact .nil,by intro h; cases h; rfl⟩
  | cons task rest ih =>
    constructor
    · intro h
      obtain ⟨u,run,next⟩ := Assign.bind_some_iff.mp h
      exact .cons (step_iff.mp run) (ih.mp next)
    · intro h
      cases h with
      | cons first more => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr more⟩

end JsProof.Test262.ErmOrder
