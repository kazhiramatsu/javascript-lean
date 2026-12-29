import Test262UsingNameRealm

/-!
Evaluate each resource initializer, run the class static elements, capture the effective disposal hook, and only then initialize the new binding. Lexical references in this profile point to those bound objects. No dynamically evaluated names or reassignment are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)

def parent (f : Frame) (b : Binding) : ObjectId :=
  if b.value.kind = .generator then genProto f.env.family else base

def allocate (f : Frame) (b : Binding) : ObjectId × Frame :=
  let (id,h) := f.heap.allocate (b.object (parent f b))
  (id,{f with heap:=h})

theorem slot (f : Frame) (b : Binding) :
    let (id,t) := allocate f b
    f.heap.node id = none ∧ ∃ o, t.heap.node id = some o ∧
      o.prototype = some (parent f b) ∧
      o.own (key "name") = some (.data (FunctionMetadata.textValue
        (b.value.title (FunctionMetadata.ascii b.name) .data)) false false true) :=
  ⟨f.heap.allocate_fresh (b.object (parent f b)),_,f.heap.node_allocate (b.object (parent f b)),
    rfl,nameSlot ..⟩

def decorate (f : Frame) (id : ObjectId) (b : Binding) : Option Frame := do
  if b.value.kind = .classValue then
    let t ← if b.overrideName then staticMethod f id (key "name") false else some f
    symbol t t.env.family
    staticMethod t id (methodKey t.env.family) (t.env.family == .async)
  else some f

def create (f : Frame) (b : Binding) : Option (Bound × Frame) := do
  let (id,t) := allocate f b
  let u ← decorate t id b
  let (ticket,h) ← UsingRun.capture (ResourceEffect.hooks u.env) u.env.family id u.heap
  guard (ticket.wrapped = (decide (u.env.family = .async) && b.value.kind != .classValue))
  return (⟨b.name,ticket⟩,{u with heap:=h})

def Created (f : Frame) (b : Binding) (out : Bound) (g : Frame) : Prop :=
  let (id,t) := allocate f b
  ∃ u, decorate t id b = some u ∧ out.name = b.name ∧ out.ticket.receiver = id ∧
    UsingRun.Captured (ResourceEffect.hooks u.env) u.env.family id u.heap out.ticket g.heap ∧
    out.ticket.wrapped = (decide (u.env.family = .async) && b.value.kind != .classValue) ∧
    g.env = u.env

theorem created {f b out g} (ok : create f b = some (out,g)) : Created f b out g := by
  obtain ⟨u,methods,rest⟩ := unpack ok
  obtain ⟨⟨item,h⟩,got,rest⟩ := unpack rest
  obtain ⟨_,wrap,last⟩ := unpack rest
  cases last
  have cap := UsingRun.captured got
  exact ⟨u,methods,rfl,cap.selection.1,cap,gate.mp wrap,rfl⟩

def enter : List Binding → Frame → Option (List Bound × Frame)
  | [],f => some ([],f)
  | b::bs,f => do
    let (item,t) ← create f b
    let (rest,u) ← enter bs t
    return (item::rest,u)

inductive Entered : List Binding → Frame → List Bound → Frame → Prop where
  | done : Entered [] f [] f
  | next : Created f b item t → Entered bs t rest u → Entered (b::bs) f (item::rest) u

theorem entered {bs f xs t} (ok : enter bs f = some (xs,t)) : Entered bs f xs t := by
  induction bs generalizing f xs t with
  | nil => cases ok; exact .done
  | cons b bs ih =>
    obtain ⟨⟨item,u⟩,one,rest⟩ := unpack ok
    obtain ⟨⟨ys,v⟩,more,last⟩ := unpack rest
    cases last
    exact .next (created one) (ih more)

theorem Entered.count {bs f xs t} (ok : Entered bs f xs t) : xs.length = bs.length := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.UsingName
