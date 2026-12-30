import Test262ErmLoopFrame

/-!
Resolve the receipt before leaving an iteration. Attach the asyncTest observer to the outer promise on the first suspension.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLoop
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


open ErmFlow (acquire Registered registered)
open ResourceEffect (lookup ref)

/-- Within this module push-self is a tag for the single source method
    that projects this.value and calls the captured array's push. No
    ResourceEffect.execute branch for the bare receiver is used. -/
def literal (v : V) : ResourceEffect.Literal :=
  ⟨some ("value",v),[.method .async ⟨false,.push .self none⟩]⟩

def method (f : Frame) (x : Ticket) : Option V := do
  guard (x.wrapped = false)
  guard (ResourceEffect.lookup f.env f.heap "x" = some x.call.thisArg)
  let ⟨false,.push .self none⟩ ← callback f.env f.heap x.call.fn | none
  load .async f.heap x.receiver "value"

theorem selected {f x v} (ok : method f x = some v) :
    x.wrapped = false ∧ x.call.thisArg = .object x.receiver ∧ x.call.args = [] ∧
    Reads f.env.family f.heap f.env.scope "x" (.object x.receiver) ∧
    callback f.env f.heap x.call.fn = some ⟨false,.push .self none⟩ ∧
    Reads .async f.heap x.receiver "value" v := by
  obtain ⟨_,raw,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨async,b⟩,code,tail⟩ := Assign.bind_some_iff.mp rest
  cases async <;> cases b <;> try cases tail; done
  rename_i atom other
  cases atom <;> cases other <;> try cases tail; done
  exact ⟨gate.mp raw,rfl,rfl,(ResourceEffect.looked_up (gate.mp same)).2,code,load_iff.mp tail⟩

def listen (b : State) : Option State :=
  if b.handlers.length = 1 then subscribe b 0 .observe else some b

def dispose (f : Frame) (x : Ticket) (v : V) (h : Heap) : Option State := do
  let value ← method f x
  guard (value = v)
  let (_,u) ← ResourceEffect.Log.run f.env f.heap "disposed" (some value)
  let (id,s) := promise {(resume h) with world := u}
  let a ← settle s id
  let b ← subscribe a id (.dispose 0)
  let c ← listen b
  returned c (.dispose 0)

def Waited (f : Frame) (x : Ticket) (v : V) (h : Heap) (t : State) : Prop :=
  method f x = some v ∧ ∃ len u a b c,
    ResourceEffect.Log.run f.env f.heap "disposed" (some v) = some (len,u) ∧
    (let (id,s) := promise {(resume h) with world := u}
     settle s id = some a ∧ subscribe a id (.dispose 0) = some b) ∧
    (if b.handlers.length = 1 then subscribe b 0 .observe else some b) = some c ∧
    fire c (.dispose 0) = some (success,t)

theorem waited {f x v h t} (ok : dispose f x v h = some t) : Waited f x v h t := by
  obtain ⟨w,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  cases gate.mp same
  obtain ⟨⟨len,u⟩,push,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,settled,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,sub,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨c,listen,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨hit,len,u,a,b,c,push,⟨settled,sub⟩,listen,ErmState.fulfilled last⟩

def step (env : Env) (v : V) (h : Heap) : Option Heap := do
  let f ← frame env v (resume h).world
  let (x,u) ← acquire f "x" .async (literal v)
  let s ← dispose u x v h
  pure (store s)

theorem iterated {env v h t} (ok : step env v h = some t) :
    ∃ f x u s, Bound env v (resume h).world f ∧ Registered f "x" .async (literal v) x u ∧
      Waited u x v h s ∧ t = store s := by
  obtain ⟨f,bind,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,usingX,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨s,finish,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,x,u,s,bound bind,registered usingX,waited finish,rfl⟩

end JsProof.Test262.ErmLoop
