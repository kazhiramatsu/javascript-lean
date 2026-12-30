import Test262ErmDiscardWrap

/-!
Await disposal of the explicit AsyncDisposableStack and return control to the client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmDiscard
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
open ErmOrder (Method)


open ErmFlow (acquire registered)
open ResourceStack (plain makeFunction native callable)
open ResourceEffect.Jobs (invoke ready react)

def use (i : ObjectId) := [ResourceEffect.ValueExpr.fresh (literal i)]

def openStack (i : ObjectId) (f : Frame) : Option (Frame × ObjectId) := do
  let t ← ResourceEffect.register f "stack" "use" (use i)
  let receiver ← resolve t "stack" "disposeAsync"
  pure (t,receiver)

def prepared (receiver : ObjectId) (h : World) : Option (Ticket × World) := do
  let (.normal [.wrapped fn obj],t) := Resources.beginDispose .async (.object receiver) h | none
  pure (⟨obj,fn,true⟩,t)

theorem prepared_iff {receiver h x t} : prepared receiver h = some (x,t) ↔
    x.wrapped = true ∧ Resources.beginDispose .async (.object receiver) h =
      (.normal [.wrapped x.target x.receiver],t) := by
  rw [prepared]
  constructor
  · cases ev : Resources.beginDispose .async (.object receiver) h with
    | mk c u =>
      intro ok
      cases c <;> try cases ok; done
      rename_i es
      cases es with
      | nil => cases ok
      | cons a tail =>
        cases a <;> cases tail <;> cases ok
        exact ⟨rfl,rfl⟩
  · rintro ⟨wrapped,ev⟩
    rw [ev]
    obtain ⟨o,fn,w⟩ := x
    change w = true at wrapped
    cases wrapped
    rfl

def release (held : ObjectId) (f : Frame) : Option (Env × State) := do
  let (t,i) ← openStack held f
  let (slot,a) := promise {world := t.heap}
  guard (slot = 3)
  let (x,h) ← prepared i a.world
  let s ← close t.env x held 3 {a with world := h}
  let u ← subscribe s 3 (.complete 1)
  let v ← subscribe u 1 (.complete 0)
  let w ← subscribe v 0 .observe
  let b ← returned w (.dispose 3)
  let c ← settle b 3
  let z ← returned c (.complete 1)
  pure (t.env,z)

def Released (held : ObjectId) (f : Frame) (env : Env) (z : State) : Prop :=
  ∃ t i a x h s u v w b c, ResourceEffect.Registered f "stack" "use" (use held) t ∧
    t.env = env ∧ resolve t "stack" "disposeAsync" = some i ∧
    promise {world := t.heap} = (3,a) ∧
    prepared i a.world = some (x,h) ∧ Closed env x held 3 {a with world := h} s ∧
    subscribe s 3 (.complete 1) = some u ∧ subscribe u 1 (.complete 0) = some v ∧
    subscribe v 0 .observe = some w ∧ fire w (.dispose 3) = some (success,b) ∧
    settle b 3 = some c ∧ fire c (.complete 1) = some (success,z)

theorem released {held f env z} (ok : release held f = some (env,z)) :
    Released held f env z := by
  obtain ⟨⟨t,i⟩,opened,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨m,reg,tail⟩ := Assign.bind_some_iff.mp opened
  obtain ⟨j,get,tail⟩ := Assign.bind_some_iff.mp tail
  cases tail
  obtain ⟨_,n,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨x,h⟩,prep,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,exit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨v,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,listen,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,finish,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,done,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨r,cont,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨t,i,_,x,h,s,u,v,w,b,c,ResourceEffect.registered reg,rfl,get,Prod.ext (gate.mp n) rfl,
    prep,closed exit,one,two,listen,ErmState.fulfilled finish,done,ErmState.fulfilled cont⟩

end JsProof.Test262.ErmDiscard
