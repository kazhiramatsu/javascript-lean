import Test262ErmOrderPlan

/-!
An ordinary call and Array.prototype.push with the exact primitive awaited result.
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

/-- Defer registers an expression arrow here. Its push returns the new
    length. Both use and adopt register block bodies with no return. -/
def arrow (a : Invocation) : Bool :=
  match a.thisArg,a.args with
  | .primitive .undef,[] => true
  | _,_ => false

def invoke (env : Env) (a : Invocation) (h : World) : Option (V × World) := do
  let ⟨false,.push item none⟩ ← ResourceEffect.callback env h a.fn | none
  let v ← ResourceEffect.atom env h a item
  let (len,t) ← ResourceEffect.Log.run env h "disposed" (some v)
  return ((if arrow a then len else .undef),t)

structure Called (env : Env) (a : Invocation) (h : World) (out : V) (t : World) : Prop where
  body : ∃ item v len, ResourceEffect.callback env h a.fn = some ⟨false,.push item none⟩ ∧
    ResourceEffect.atom env h a item = some v ∧
    ResourceEffect.Log.run env h "disposed" (some v) = some (len,t) ∧
    out = (if arrow a then len else .undef)

theorem called {env a h out t} (ok : invoke env a h = some (out,t)) :
    Called env a h out t := by
  obtain ⟨⟨async,body⟩,closure,rest⟩ := Assign.bind_some_iff.mp ok
  cases async <;> try cases rest; done
  cases body <;> try cases rest; done
  rename_i item second
  cases second <;> try cases rest; done
  obtain ⟨v,read,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨len,u⟩,push,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨item,v,len,closure,read,push,rfl⟩

/-- One synchronous segment per callback. The first segment begins
    immediately. The next one cannot run until the preceding Await job.
    There is no eligible methodless entry or sync fallback in this profile. -/
def advance (env : Env) (out : Nat) (c : Cursor) (s : State) : Option Machine := do
  match Resources.next c with
  | .done (.ok .undef) => pure ⟨← settle s out,none⟩
  | .call a false rest =>
    let (v,h) ← invoke env a s.world
    let (slot,t) := promise {s with world := h}
    let u ← settle t slot (← pack (.ok v))
    waitFor out slot rest u
  | _ => none

inductive Segment (env : Env) (out : Nat) (c : Cursor) (s : State) : Machine → Prop where
  | done : Resources.next c = .done (.ok .undef) → settle s out = some t →
      Segment env out c s ⟨t,none⟩
  | call : Resources.next c = .call a false rest → Called env a s.world v h →
      promise {s with world := h} = (slot,t) → pack (.ok v) = some r →
      settle t slot r = some u → subscribe u slot (.dispose out) = some z →
      Segment env out c s ⟨z,some (out,rest)⟩

theorem segment {env out c s m} (ok : advance env out c s = some m) :
    Segment env out c s m := by
  cases head : Resources.next c with
  | wait => rw [advance,head] at ok; cases ok
  | done result =>
    rw [advance,head] at ok
    cases result with
    | error _ => cases ok
    | ok v =>
      cases v <;> try cases ok; done
      rename_i x
      cases x <;> try cases ok; done
      obtain ⟨t,done,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .done head done
  | call a wrapped rest =>
    rw [advance,head] at ok
    cases wrapped <;> try cases ok; done
    obtain ⟨⟨v,h⟩,call,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨r,value,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨u,done,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨z,queued,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    exact .call head (called call) rfl value done queued

end JsProof.Test262.ErmOrder
