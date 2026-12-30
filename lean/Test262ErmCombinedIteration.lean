import Test262ErmLoop
import Test262ErmSync

/-!
Synchronous loop frame and invocation. A method tagged locally as push-self reads this.value and appends that value to a captured array. Registration, invocation and disposal share the same receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmCombined
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmFlow (acquire Registered registered)
open ResourceEffect (callback ref)
open UsingRun (Ticket)
open ErmLoop (Header Atom)
open ErmSync (log compare)

abbrev lex := ErmLoop.lex
/-- A fresh lexical frame for each iteration, with the unchanged array
    reference captured from the enclosing binding. -/
def frame (env : Env) (v : V) (h : World) : Option Frame := do
  let i ← ref env h "disposed"
  let t ← ErmLocal.frame .sync ["i","x","disposed"] h
  let u ← ResourceEffect.assign t "disposed" (.object i)
  let f ← ResourceEffect.assign u "i" v
  guard (ref f.env f.heap "disposed" = some i)
  guard (ResourceEffect.lookup f.env f.heap "i" = some v)
  pure f

structure Bound (env : Env) (v : V) (h : World) (f : Frame) : Prop where
  captured : ∃ i, ref env h "disposed" = some i ∧ ref f.env f.heap "disposed" = some i
  index : Reads f.env.family f.heap f.env.scope "i" v
  fresh : ∃ t u i, ref env h "disposed" = some i ∧ ErmLocal.frame .sync ["i","x","disposed"] h = some t ∧
    ResourceEffect.assign t "disposed" (.object i) = some u ∧
    ResourceEffect.assign u "i" v = some f

theorem bound {env v h f} (ok : frame env v h = some f) : Bound env v h f := by
  obtain ⟨i,outer,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,alias,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,binding,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,same,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,read,tail⟩ := Assign.bind_some_iff.mp last
  cases tail
  exact ⟨⟨i,outer,gate.mp same⟩,(ResourceEffect.looked_up (gate.mp read)).2,⟨t,u,i,outer,made,alias,binding⟩⟩

/-- Within this module push-self is a tag for the single source method
    that projects this.value and calls the captured array's push. No
    ResourceEffect.execute branch for the bare receiver is used. -/
def literal (v : V) : ResourceEffect.Literal :=
  ⟨some ("value",v),[.method .sync ⟨false,.push .self none⟩]⟩

def method (f : Frame) (x : Ticket) : Option V := do
  guard (x.wrapped = false)
  guard (ResourceEffect.lookup f.env f.heap "x" = some x.call.thisArg)
  let ⟨false,.push .self none⟩ ← callback f.env f.heap x.call.fn | none
  load .sync f.heap x.receiver "value"

theorem selected {f x v} (ok : method f x = some v) :
    x.wrapped = false ∧ x.call.thisArg = .object x.receiver ∧ x.call.args = [] ∧
    Reads f.env.family f.heap f.env.scope "x" (.object x.receiver) ∧
    callback f.env f.heap x.call.fn = some ⟨false,.push .self none⟩ ∧
    Reads .sync f.heap x.receiver "value" v := by
  obtain ⟨_,raw,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,same,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨async,b⟩,code,tail⟩ := Assign.bind_some_iff.mp rest
  cases async <;> cases b <;> try cases tail; done
  rename_i atom other
  cases atom <;> cases other <;> try cases tail; done
  exact ⟨gate.mp raw,rfl,rfl,(ResourceEffect.looked_up (gate.mp same)).2,code,load_iff.mp tail⟩


def invoke (f : Frame) (x : Ticket) (expected : V) : Resources.Invoke ResourcePromise.Data := fun a h => do
  guard (a = x.call)
  let v ← method {f with heap := h} x
  guard (v = expected)
  let (_,t) ← ResourceEffect.Log.run f.env h "disposed" (some v)
  pure (.ok .undef,t)

theorem invoked {f x a h r u expected} (ok : invoke f x expected a h = some (r,u)) :
    a = x.call ∧ r = .ok .undef ∧ ∃ n, method {f with heap := h} x = some expected ∧
      ResourceEffect.Log.run f.env h "disposed" (some expected) = some (n,u) := by
  obtain ⟨_,eq,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,code,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,vEq,rest⟩ := Assign.bind_some_iff.mp rest
  cases gate.mp vEq
  obtain ⟨⟨n,t⟩,write,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨gate.mp eq,rfl,n,code,write⟩

def step (env : Env) (v : V) (h : World) : Option World := do
  let f ← frame env v h
  let (x,u) ← acquire f "x" .sync (literal v)
  let z ← invoke u x v x.call u.heap
  pure z.2

def IterationStep (env : Env) (v : V) (h t : World) : Prop :=
  ∃ f x u n, Bound env v h f ∧ Registered f "x" .sync (literal v) x u ∧ method u x = some v ∧
    ResourceEffect.Log.run u.env u.heap "disposed" (some v) = some (n,t) ∧
    Resources.Drained 39 (invoke u x v) [x.entry] (.ok Value.undef) u.heap (.ok .undef,t)

theorem iterated {env v h t} (ok : step env v h = some t) : IterationStep env v h t := by
  obtain ⟨f,bind,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,u⟩,usingX,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,z⟩,call,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨_,eq,n,code,write⟩ := invoked call
  subst r
  refine ⟨f,x,u,n,bound bind,registered usingX,code,write,
    Resources.Drained.normal ?_ call .nil⟩
  unfold UsingRun.Ticket.entry
  rw [(selected code).1]
  rfl

end JsProof.Test262.ErmCombined
