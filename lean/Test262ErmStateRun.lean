import Test262ErmStateAwait

/-!
The getter is read at the assertion point. The success of the callback and the disposal are distinct promises.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmState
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
open ErmLocal (Resource)
open ResourceEffect.Jobs (seed tick Step)

theorem prepared {p m n} (ok : prepare p m = some n) :
    ∃ a b, subscribe m.queue 2 (.complete 1) = some a ∧
      subscribe a 1 (if p.first.isSome then .relay 0 else .complete 0) = some b ∧
      subscribe b 0 .observe = some n.queue ∧ n.suspended = m.suspended := by
  obtain ⟨a,one,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨b,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,three,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨a,b,one,two,three,rfl⟩

inductive Waited (env : Env) (m : Machine) (t : State) : Program → Prop where
  | empty : m.suspended = none → fire m.queue (.complete 1) = some (success,t) →
      Waited env m t .empty
  | getters : Step env m n → n.suspended = none → fire n.queue (.complete 1) = some (success,t) →
      ErmOrder.getter env t "stack" b = some () → Waited env m t (.getters x b y d)

theorem waited {p env m t} (ok : wait p env m = some t) : Waited env m t p := by
  cases p with
  | empty =>
    obtain ⟨_,none,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨q,fire,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have hit := gate.mp none
    apply Waited.empty _ (fulfilled fire)
    change m.suspended.isNone = true at hit
    cases eq : m.suspended with
    | none => rfl
    | some _ => rw [eq] at hit; cases hit
  | getters x b y d =>
    obtain ⟨n,advance,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,none,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨s,fire,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨⟩,get,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have hit := gate.mp none
    refine .getters (ResourceEffect.Jobs.head advance) ?_ (fulfilled fire) get
    cases eq : n.suspended with
    | none => rfl
    | some _ => rw [eq] at hit; cases hit

/-- The second function does not await or dispose. Its own promise must
    nevertheless be created, fulfilled and awaited by the outer caller. -/
def live (r : Resource) (b : Bool) (s : State) : Option State := do
  let t ← returned s (.relay 0)
  let (slot,u) := promise t
  let f ← enter u.world (some r)
  let v := {u with world := f.heap}
  ErmOrder.getter f.env v "stack" b
  let w ← settle v slot
  subscribe w slot (.complete 0)

theorem still_open {r b s v} (ok : live r b s = some v) :
    ∃ t slot u f w, fire s (.relay 0) = some (success,t) ∧ promise t = (slot,u) ∧
      enter u.world (some r) = some f ∧
      ErmOrder.getter f.env {u with world := f.heap} "stack" b = some () ∧
      settle {u with world := f.heap} slot = some w ∧ subscribe w slot (.complete 0) = some v := by
  obtain ⟨t,next,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,body,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨⟩,get,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,done,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,_,_,f,w,fulfilled next,rfl,body,get,done,last⟩

def second (p : Program) (s : State) : Option State :=
  match p with
  | .empty => some s
  | .getters _ _ r b => live r b s

def Outcome (p : Program) (s : State) : Prop :=
  match p with
  | .empty => s.jobs.fresh = 3
  | .getters r .. =>
    s.jobs.fresh = 5 ∧ ErmClosed.outcome (s.jobs.lookup 4) = some success ∧
    ErmClosed.outcome (s.jobs.lookup 3) = some (.fulfilled (.scalar (.number (.ofNat r.returned))))

instance (p : Program) (s : State) : Decidable (Outcome p s) := by
  cases p <;> unfold Outcome <;> infer_instance

def Post (p : Program) (s : State) : Prop :=
  Outcome p s ∧ s.executed = p.schedule ∧ s.finished = some success ∧
  s.jobs.queue = [] ∧ s.jobs.unhandled = [] ∧
  ErmClosed.outcome (s.jobs.lookup 2) = some success ∧
  ErmClosed.outcome (s.jobs.lookup 1) = some success ∧
  ErmClosed.outcome (s.jobs.lookup 0) = some success

instance (p : Program) (s : State) : Decidable (Post p s) := by
  unfold Post
  infer_instance

def run (p : Program) : Option State := do
  let f ← enter caller.world p.first
  let (a,m) ← ResourceEffect.Jobs.begin f.env (seed f.heap) "stack"
  guard (a.out = 2)
  let n ← prepare p m
  let s ← wait p f.env n
  let t ← settle s 1
  let u ← second p t
  let v ← ResourceQueue.run 2 u
  guard (Post p v)
  return v

end JsProof.Test262.ErmState
