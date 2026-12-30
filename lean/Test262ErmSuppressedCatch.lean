import Test262ErmSuppressedCapture

/-!
The later catch is a second invocation of the same parsed body with the same two lexical values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmSuppressed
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
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmAbrupt (Block Wave Delay Decl Unwinds Handled Bound)

def fields (h : World) (i : ObjectId) (err prev : V) : Option Unit := do
  ResourceEffect.wrapper .sync h i
  let o ← h.node i
  guard (o.own Resources.errorKey = some (Resources.hidden err))
  guard (o.own Resources.suppressedKey = some (Resources.hidden prev))
  guard (load .async h i "error" = some err)
  guard (load .async h i "suppressed" = some prev)

structure Fields (h : World) (i : ObjectId) (err prev : V) : Prop where
  native : h.extra.errorData i = true
  ancestry : ∃ o, h.node i = some o ∧ Prototypes.leads h o.prototype 39
  own : ∃ o, h.node i = some o ∧
    o.own Resources.errorKey = some (Resources.hidden err) ∧
    o.own Resources.suppressedKey = some (Resources.hidden prev)
  latest : Reads .async h i "error" err
  older : Reads .async h i "suppressed" prev

theorem seen {h i e r} (ok : fields h i e r = some ()) : Fields h i e r := by
  obtain ⟨⟨⟩,kind,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨obj,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,left,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,right,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,now,before⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨native,o,node,walk,_⟩ := ResourceEffect.ancestry kind
  exact ⟨native,⟨o,node,walk⟩,⟨obj,found,gate.mp left,gate.mp right⟩,load_iff.mp (gate.mp now),load_iff.mp (gate.mp before)⟩

def inspect (p : Program) (c : Capture) (prior slot : Nat) (s : State) :
    Option ErmFailure.Thrown := do
  let (r,t) ← fire s (.relay slot)
  let .rejected (.object e) := r | none
  guard (e ≠ prior)
  fields t.world e (c.get p.current) (c.get p.prior)
  let q ← settle t slot
  pure ⟨e,← returned q (.complete 0)⟩

theorem inspected {p c prior slot s out} (ok : inspect p c prior slot s = some out) :
    ∃ t q, fire s (.relay slot) = some (.rejected (.object out.error),t) ∧
      out.error ≠ prior ∧ Fields t.world out.error (c.get p.current) (c.get p.prior) ∧
      settle t slot = some q ∧ fire q (.complete 0) = some (success,out.queue) := by
  obtain ⟨⟨r,t⟩,head,rest⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | fulfilled _ => cases rest
  | rejected v =>
    cases v <;> try cases rest; done
    obtain ⟨_,diff,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨q,done,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,finished,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨t,q,head,gate.mp diff,seen read,done,ErmState.fulfilled finished⟩

def again (p : Program) (c : Capture) (a : ErmFailure.Thrown) : Option ErmFailure.Thrown := do
  let (slot,t) := promise a.queue
  let (body,u) := promise t
  let b ← setup p c u.world
  let w ← ErmAbrupt.launch body u b
  let v ← subscribe w.state body (.relay slot)
  let y ← subscribe v slot (.complete 0)
  let z ← ErmAbrupt.finish false body w.resume y
  inspect p c a.error slot z

structure Second (p : Program) (c : Capture) (a out : ErmFailure.Thrown) : Prop where
  trace : ∃ slot t body u b w v y z, promise a.queue = (slot,t) ∧ promise t = (body,u) ∧
    setup p c u.world = some b ∧
    Unwinds body b.frame.env b.items b.prior {u with world := b.frame.heap} w ∧
    subscribe w.state body (.relay slot) = some v ∧ subscribe v slot (.complete 0) = some y ∧
    ErmAbrupt.finish false body w.resume y = some z ∧ inspect p c a.error slot z = some out

theorem repeated {p c a out} (ok : again p c a = some out) : Second p c a out := by
  obtain ⟨b,env,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,calls,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,sub,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨y,outer,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,done,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨_,_,_,_,b,w,v,y,z,rfl,rfl,env,ErmAbrupt.unwind_sound calls,sub,outer,done,last⟩

end JsProof.Test262.ErmSuppressed
