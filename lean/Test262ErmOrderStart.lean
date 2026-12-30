import Test262ErmOrderPush

/-!
Publish disposal and register the two enclosing continuations.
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

def getter (env : Env) (s : State) (name : String) (expected : Bool) : Option Unit := do
  let i ← ResourceEffect.ref env s.world name
  guard (load .async s.world i "disposed" = some (flag expected))

theorem fetched {env s name expected} (ok : getter env s name expected = some ()) :
    ∃ i, ResourceEffect.ref env s.world name = some i ∧
      Reads .async s.world i "disposed" (flag expected) := by
  obtain ⟨i,ref,test⟩ := Assign.bind_some_iff.mp ok
  exact ⟨i,ref,load_iff.mp (gate.mp test)⟩

/-- The first close publishes the disposed state, then enters the
    first callback on the original synchronous stack. -/
def begin (env : Env) (s : State) (name : String) : Option Machine := do
  guard (env.family = .async)
  let i ← resolve ⟨env,s.world⟩ name "disposeAsync"
  let (slot,q) := promise s
  let (.normal entries,h) := Resources.beginDispose .async (.object i) q.world | none
  guard (slot = 2)
  advance env slot {todo := entries} {q with world := h}

structure Started (env : Env) (s : State) (name : String) (m : Machine) : Prop where
  selection : env.family = .async ∧ ∃ i q entries h,
    resolve ⟨env,s.world⟩ name "disposeAsync" = some i ∧ promise s = (2,q) ∧
    Resources.beginDispose .async (.object i) q.world = (.normal entries,h) ∧
    Segment env 2 {todo := entries} {q with world := h} m

theorem started {env s name m} (ok : begin env s name = some m) : Started env s name m := by
  obtain ⟨_,kind,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,member,rest⟩ := Assign.bind_some_iff.mp rest
  cases d : Resources.beginDispose .async (.object i) (promise s).2.world with
  | mk completion h =>
    change (do
      let (.normal entries,u) := Resources.beginDispose .async (.object i) (promise s).2.world | none
      guard ((promise s).1 = 2)
      advance env (promise s).1 {todo := entries} { (promise s).2 with world := u}) = some m at rest
    rw [d] at rest
    cases completion <;> try cases rest; done
    obtain ⟨_,id,go⟩ := Assign.bind_some_iff.mp rest
    have slot := gate.mp id
    rw [slot] at go
    exact ⟨gate.mp kind,i,_,_,_,member,Prod.ext slot rfl,d,segment go⟩

/-- A second disposeAsync returns a different, already fulfilled
    promise. It must preserve a suspended continuation of the first. -/
def again (env : Env) (s : State) (name : String) (expected : Bool) : Option (Nat × State) := do
  getter env s name expected
  let i ← resolve ⟨env,s.world⟩ name "disposeAsync"
  let (slot,q) := promise s
  guard (q.world.extra.stacks i = some (.async,.disposed))
  guard (slot ≠ 2)
  return (slot,← settle q slot)

theorem repeated {env s name expected slot t}
    (ok : again env s name expected = some (slot,t)) :
    getter env s name expected = some () ∧ slot ≠ 2 ∧ ∃ i q,
      resolve ⟨env,s.world⟩ name "disposeAsync" = some i ∧ promise s = (slot,q) ∧
      Resources.beginDispose .async (.object i) q.world = (.normal [],q.world) ∧
      settle q slot = some t := by
  obtain ⟨⟨⟩,check,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,member,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,shut,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ne,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,done,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨check,gate.mp ne,i,_,member,rfl,(Resources.closed (gate.mp shut)).2.2,done⟩

def join (a : Action) (env : Env) (s : State) : Option State :=
  match a with
  | .twice false expected .. => do
    let (_,t) ← again env s "stack" expected
    settle t 1
  | .twice true .. => subscribe s 2 (.relay 1)
  | _ => subscribe s 2 (.complete 1)

def listen (a : Action) (env : Env) (m : Machine) : Option Machine := do
  let t ← join a env m.queue
  let u ← subscribe t 1 (.complete 0)
  return {m with queue := ← subscribe u 0 .observe}

theorem installed {a env m n} (ok : listen a env m = some n) :
    ∃ t u, join a env m.queue = some t ∧ subscribe t 1 (.complete 0) = some u ∧
    subscribe u 0 .observe = some n.queue ∧ n.suspended = m.suspended := by
  obtain ⟨t,body,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,outer,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨q,done,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨t,u,body,outer,done,rfl⟩

end JsProof.Test262.ErmOrder
