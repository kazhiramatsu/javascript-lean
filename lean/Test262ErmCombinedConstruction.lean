import Test262ErmCombinedClass

/-!
In a class static block, construction follows disposal. In a derived constructor, the pending this binding stays empty until the base effects in finally have succeeded.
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


def inner (m : Method) (f : Frame) : Option Frame := do
  let (x,u) ← acquire f "x" .sync (ErmFlow.literal .sync m)
  let t ← release u.env [x] .undef u.heap
  pure {u with heap := t}

def ReleasedInside (m : Method) (f u : Frame) : Prop :=
  ∃ x a, Registered f "x" .sync (ErmFlow.literal .sync m) x a ∧
    Released a.env [x] .undef a.heap u.heap ∧ u.env = a.env

theorem inside {m f u} (ok : inner m f = some u) : ReleasedInside m f u := by
  obtain ⟨⟨x,a⟩,reg,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,closed,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨x,a,registered reg,released closed,rfl⟩

def staticBlock (p : Static) (h : World) : Option World := do
  let f ← start ["x"] h
  let (cls,t) := define baseParent f.heap
  let u ← inner p.method {f with heap := t}
  let (_,z) ← instanceOf cls u.heap
  compare u.env z p.expected

def StaticDone (p : Static) (h z : World) : Prop :=
  ∃ f cls t u i a, start ["x"] h = some f ∧ define baseParent f.heap = (cls,t) ∧
    ReleasedInside p.method {f with heap := t} u ∧ Constructed cls u.heap i a ∧
    compare u.env a p.expected = some z

theorem static_first {p h z} (ok : staticBlock p h = some z) : StaticDone p h z := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,closed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,a⟩,new,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,_,_,u,i,a,init,rfl,inside closed,constructed new,last⟩

def bind (old : Option ObjectId) (id : ObjectId) : Option ObjectId :=
  match old with
  | none => some id
  | some _ => none

def superCall (parent child : Class) (arg : Nat) (f : Frame) (self : Option ObjectId) :
    Option (ObjectId × World) := do
  let fn ← f.heap.node child.ctor
  guard (fn.prototype = some parent.ctor)
  guard (ResourceStack.callable f.heap parent.ctor)
  let (i,u) ← instanceOf child f.heap
  let t ← ResourceEffect.Log.push f.env u "disposed" (num arg)
  let receiver ← bind self i
  pure (receiver,t)

structure BoundThis (parent child : Class) (arg : Nat) (f : Frame) (i : ObjectId) (t : World) : Prop where
  parentLink : ∃ fn, f.heap.node child.ctor = some fn ∧ fn.prototype = some parent.ctor
  callable : ResourceStack.callable f.heap parent.ctor = true
  effects : ∃ u, Constructed child f.heap i u ∧
    ResourceEffect.Log.push f.env u "disposed" (num arg) = some t
  receiver : bind none i = some i

theorem bound_this {parent child arg f old i t} (ok : superCall parent child arg f old = some (i,t)) :
    old = none ∧ BoundThis parent child arg f i t := by
  obtain ⟨fn,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,proto,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,call,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨id,u⟩,alloc,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,write,last⟩ := Assign.bind_some_iff.mp rest
  cases old <;> cases last
  exact ⟨rfl,⟨fn,node,gate.mp proto⟩,gate.mp call,⟨u,constructed alloc,write⟩,rfl⟩

/-- This projection requires normal disposal, which bypasses the catch.
    The finally block then performs a single SuperCall. -/
def derivedBody (p : Adjacent) (h : World) : Option World := do
  let f ← start ["x"] h
  let (parent,a) := define baseParent f.heap
  let (child,b) ← derive parent a
  let u ← inner p.method {f with heap := b}
  let (_,t) ← superCall parent child p.pushed u none
  compare u.env t p.expected

def DerivedDone (p : Adjacent) (h z : World) : Prop :=
  ∃ f parent a child b u i t, start ["x"] h = some f ∧ define baseParent f.heap = (parent,a) ∧
    Derived parent a child b ∧ ReleasedInside p.method {f with heap := b} u ∧
    BoundThis parent child p.pushed u i t ∧ compare u.env t p.expected = some z

theorem base_after_close {p h z} (ok : derivedBody p h = some z) : DerivedDone p h z := by
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨child,b⟩,parent,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨u,closed,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,t⟩,base,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,_,_,child,b,u,i,t,init,rfl,derived parent,inside closed,(bound_this base).2,last⟩

end JsProof.Test262.ErmCombined
