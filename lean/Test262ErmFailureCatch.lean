import Test262ErmFailureStart

/-!
The second call must reject a different wrapper that contains the same captured objects.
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

/-- Check the catch body using ordinary instanceof and ordinary property
    reads. The dynamic class is the realm's SuppressedError. -/
def fields (h : World) (i : ObjectId) (c : Captured) (a b : Which) : Option Unit := do
  ResourceEffect.wrapper .sync h i
  guard (load .async h i "error" = some (.object (c.pick a)))
  guard (load .async h i "suppressed" = some (.object (c.pick b)))

theorem fields_seen {h i c a b} (ok : fields h i c a b = some ()) :
    h.extra.errorData i = true ∧
    (∃ obj, h.node i = some obj ∧ Prototypes.leads h obj.prototype 39) ∧
    Reads .async h i "error" (.object (c.pick a)) ∧
    Reads .async h i "suppressed" (.object (c.pick b)) := by
  obtain ⟨⟨⟩,is,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,err,prev⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨native,o,node,walk,_⟩ := ResourceEffect.ancestry is
  exact ⟨native,⟨o,node,walk⟩,load_iff.mp (gate.mp err),load_iff.mp (gate.mp prev)⟩

/-- Run the second call, including its nested catch and the outer
    caller's await. No unhandled step or synthetic catch value is used. -/
def repeatCall (p : Program) (c : Captured) (a b : Which) (prior : Thrown) : Option Thrown := do
  let (wrapper,s) := promise prior.queue
  let (body,t) := promise s
  guard (wrapper = 8 ∧ body = 9)
  let next ← launch p (some c) body t
  let u ← subscribe next.queue body (.relay wrapper)
  let v ← subscribe u wrapper (.complete 0)
  let w ← rejected body next.error v
  let (r,x) ← fire w (.relay wrapper)
  guard (r = .rejected (.object next.error))
  guard (prior.error ≠ next.error)
  fields x.world next.error c a b
  let y ← settle x wrapper
  let z ← returned y (.complete 0)
  return ⟨next.error,z⟩

structure Caught (p : Program) (c : Captured) (a b : Which) (prior result : Thrown) : Prop where
  reactions : ∃ s t wrapper body next u v w x y,
    promise prior.queue = (wrapper,s) ∧ promise s = (body,t) ∧ wrapper = 8 ∧ body = 9 ∧
    Launched p (some c) body t next ∧ result.error = next.error ∧ prior.error ≠ next.error ∧
    subscribe next.queue body (.relay wrapper) = some u ∧ subscribe u wrapper (.complete 0) = some v ∧
    rejected body next.error v = some w ∧
    fire w (.relay wrapper) = some (.rejected (.object next.error),x) ∧
    fields x.world next.error c a b = some () ∧ settle x wrapper = some y ∧
    fire y (.complete 0) = some (success,result.queue)

theorem caught {p c a b first last} (ok : repeatCall p c a b first = some last) :
    Caught p c a b first last := by
  obtain ⟨_,ids,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨n,again,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨u,sub,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨v,back,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,bad,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨r,x⟩,fire,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,same,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨_,diff,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨⟨⟩,get,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨y,done,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨z,resume,eq⟩ := Assign.bind_some_iff.mp tail
  cases eq
  rw [gate.mp same] at fire
  exact ⟨_,_,_,_,n,u,v,w,x,y,rfl,rfl,(gate.mp ids).1,(gate.mp ids).2,launched again,
    rfl,gate.mp diff,sub,back,bad,fire,get,done,ErmState.fulfilled resume⟩

def finalCall (p : Program) (c : Option Captured) (t : Thrown) : Option Thrown :=
  match p,c with
  | .single ..,none => some t
  | .pair _ _ _ _ a b,some pair => repeatCall p pair a b t
  | _,_ => none

end JsProof.Test262.ErmFailure
