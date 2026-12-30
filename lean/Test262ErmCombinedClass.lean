import Test262ErmCombinedGenerator
import ObjectClassConstructor
import ObjectConstructorRealm

/-!
Projected class construction. Both constructor and instance links are installed. Extends uses IsConstructor and Get. An ordinary base allocates through the supplied newTarget.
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


open ClassDefinition (Parent)

structure Class where
  ctor : ObjectId
  proto : ObjectId

def baseParent : Parent := ⟨1,some 0⟩

def define (parent : Parent) (h : World) : Class × World :=
  let proto : Object := {prototype := parent.proto}
  let (p,t) := h.allocate proto
  let fn : Object := {prototype := some parent.ctor}
  let (i,u) := t.allocate (fn.put (key "prototype") (ResourceStack.fixed (.object p)))
  let z := u.setNode p (proto.put (key "constructor") (ResourceStack.native i))
  let store := {z.extra.store with functions := i :: z.extra.store.functions}
  (⟨i,p⟩,{z with extra := {z.extra with store := store}})

def heritage (base : Class) : ClassDefinition.Heritage (Resources.Slots ResourcePromise.Data) :=
  ClassDefinition.Callable.ordinary.ops base.ctor 1
    (fun h i => Objects.get (ResourceStack.calls .sync) h i (key "prototype") (.object i) h.nodes.length)

def derive (base : Class) (h : World) : Option (Class × World) := do
  let (.normal parent,u) ← ClassDefinition.select (heritage base) h (.object base.ctor) | none
  guard (parent.ctor = base.ctor)
  guard (parent.proto = some base.proto)
  pure (define parent u)

def Derived (base : Class) (h : World) (child : Class) (t : World) : Prop :=
  ∃ u, ClassDefinition.Selected (heritage base) h (.object base.ctor)
    (.normal ⟨base.ctor,some base.proto⟩,u) ∧
    define ⟨base.ctor,some base.proto⟩ u = (child,t)

theorem derived {base h child t} (ok : derive base h = some (child,t)) : Derived base h child t := by
  obtain ⟨⟨result,u⟩,check,rest⟩ := Assign.bind_some_iff.mp ok
  cases result <;> try cases rest; done
  rename_i parent
  obtain ⟨_,ctor,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,proto,last⟩ := Assign.bind_some_iff.mp rest
  have shape : parent = ⟨base.ctor,some base.proto⟩ := by
    have left := gate.mp ctor
    have right := gate.mp proto
    rw [← left,← right]
  cases shape
  exact ⟨u,ClassDefinition.select_iff.mp check,Option.some.inj last⟩

def allocation (h : World) : ConstructorRealm.Ops (Resources.Slots ResourcePromise.Data) :=
  ⟨ResourceStack.calls .sync,fun _ => some ⟨0,1⟩,h.nodes.length⟩

def instanceOf (target : Class) (h : World) : Option (ObjectId × World) := do
  guard (load .sync h target.ctor "prototype" = some (.object target.proto))
  let (.normal i,t) ← ConstructorRealm.create (allocation h) target.ctor h | none
  let obj ← t.node i
  guard (obj.prototype = some target.proto)
  pure (i,t)

structure Constructed (target : Class) (h : World) (i : ObjectId) (t : World) : Prop where
  read : Reads .sync h target.ctor "prototype" (.object target.proto)
  created : ConstructorRealm.Created (allocation h) target.ctor h (.normal i,t)
  prototype : ∃ obj, t.node i = some obj ∧ obj.prototype = some target.proto

theorem constructed {target h i t} (ok : instanceOf target h = some (i,t)) :
    Constructed target h i t := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,u⟩,created,rest⟩ := Assign.bind_some_iff.mp rest
  cases r <;> try cases rest; done
  obtain ⟨obj,node,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,proto,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨load_iff.mp (gate.mp read),ConstructorRealm.create_iff.mp created,obj,node,gate.mp proto⟩

end JsProof.Test262.ErmCombined
