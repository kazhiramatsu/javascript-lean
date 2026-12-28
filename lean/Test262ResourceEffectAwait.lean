import Test262ResourceEffectRegister
import Test262ResourceThrows

/-! The synchronous fallback wrapper allocates its own promise before the call. Its fulfillment value is always undefined. A direct throw from an unwrapped, non-async callback resumes immediately. The callbacks in this fragment never return thenables or suspend inside their bodies. -/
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
open ResourceQueue (State promise settle subscribe)
open Resources (Invocation Cursor Pending)

def pack : Pending V → Option Async.Outcome
  | .ok (.primitive v) => some (.fulfilled (.scalar v))
  | .error (.object i) => some (.rejected (.object i))
  | .error (.primitive v) => some (.rejected (.scalar v))
  | _ => none

def unpack : Async.Outcome → Option (Pending V)
  | .fulfilled (.scalar v) => some (.ok (.primitive v))
  | .rejected (.object i) => some (.error (.object i))
  | .rejected (.scalar v) => some (.error (.primitive v))
  | _ => none

theorem round_trip {v r} (ok : pack v = some r) : unpack r = some v := by
  cases v with
  | ok v | error v => cases v <;> cases ok <;> rfl

inductive Result where
  | inlineError (e : V)
  | waitFor (id : Nat)

def ready (slot : Option Nat) (s : State) (r : Pending V) : Option (Result × State) := do
  let (id,t) := match slot with
    | none => promise s
    | some id => (id,s)
  return (.waitFor id,← settle t id (← pack r))

def react (wrapped async : Bool) (id : Option Nat) (result : Pending V) (s : State) :
    Option (Result × State) := do
  if async then ready id s result
  else match Resources.reply wrapped result with
    | .resumeNow e => return (.inlineError e,s)
    | .awaitValue answer => ready id s answer

def invoke (env : Env) (a : Invocation) (wrapped : Bool) (s : State) :
    Option (Result × State) := do
  let f ← callback env s.world a.fn
  guard (!(wrapped && f.async))
  let (slot,t) := if wrapped || f.async then
      let (i,t) := promise s
      (some i,t)
    else (none,s)
  let (r,h) ← execute env t.world a f.body
  react wrapped f.async slot r {t with world := h}

theorem sync_throw (s : State) (err : V) :
    react false false none (.error err) s = some (.inlineError err,s) := rfl

theorem rejected (s : State) (i : Nat) (err : V) :
    react false true (some i) (.error err) s =
      react true false (some i) (.error err) s := rfl

theorem discarded (s : State) (i : Nat) (v : V) :
    react true false (some i) (.ok v) s = ready (some i) s (.ok .undef) := rfl

/-- At most one disposal task can suspend. A second call on the
same stack finishes immediately and leaves this continuation intact. -/
structure Machine where
  queue : State
  suspended : Option (Nat × Cursor) := none

def waitFor (out id : Nat) (c : Cursor) (s : State) : Option Machine := do
  let t ← subscribe s id (.dispose out)
  return ⟨t,some (out,c)⟩

def advance (env : Env) (out : Nat) : Nat → Cursor → State → Option Machine
  | 0,_,_ => none
  | n+1,c,s => do
    match Resources.next c with
    | .done result =>
      let t ← settle s out (← pack result)
      return ⟨t,none⟩
    | .wait rest =>
      let (id,u) ← ResourceQueue.resolved s
      waitFor out id rest u
    | .call a wrapped rest =>
      let (ans,t) ← invoke env a wrapped s
      match ans with
      | .waitFor id => waitFor out id rest t
      | .inlineError e =>
        let (c',h) := Resources.continueWith 39 rest (.error e) false t.world
        advance env out n c' {t with world := h}

inductive Segment (env : Env) (out : Nat) : Cursor → State → Machine → Prop where
  | done : Resources.next c = .done result → pack result = some r →
      settle s out r = some t → Segment env out c s ⟨t,none⟩
  | empty : Resources.next c = .wait rest → ResourceQueue.resolved s = some (ticket,u) →
      subscribe u ticket (.dispose out) = some t → Segment env out c s ⟨t,some (out,rest)⟩
  | awaitCall : Resources.next c = .call a wrapped rest →
      invoke env a wrapped s = some (.waitFor ticket,t) → subscribe t ticket (.dispose out) = some u →
      Segment env out c s ⟨u,some (out,rest)⟩
  | thrown : Resources.next c = .call a wrapped rest →
      invoke env a wrapped s = some (.inlineError e,t) →
      Resources.continueWith 39 rest (.error e) false t.world = (restCursor,h) →
      Segment env out restCursor {t with world := h} m → Segment env out c s m

theorem segment {env out n c s m} (ok : advance env out n c s = some m) :
    Segment env out c s m := by
  induction n generalizing c s with
  | zero => cases ok
  | succ n ih =>
    cases action : Resources.next c with
    | done result =>
      rw [advance,action] at ok
      obtain ⟨r,value,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨t,settled,last⟩ := Assign.bind_some_iff.mp rest
      cases last
      exact .done action value settled
    | wait rest =>
      rw [advance,action] at ok
      obtain ⟨⟨i,t⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨u,sub,last⟩ := Assign.bind_some_iff.mp tail
      cases last
      exact .empty action ready sub
    | call a wrap rest =>
      rw [advance,action] at ok
      obtain ⟨⟨ans,t⟩,answer,tail⟩ := Assign.bind_some_iff.mp ok
      cases ans with
      | waitFor i =>
        obtain ⟨u,sub,last⟩ := Assign.bind_some_iff.mp tail
        cases last
        exact .awaitCall action answer sub
      | inlineError e => exact .thrown action answer (Prod.ext rfl rfl) (ih tail)

end Jobs

end JsProof.Test262.ResourceEffect
