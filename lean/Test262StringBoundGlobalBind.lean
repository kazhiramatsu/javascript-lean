import Test262StringBoundGlobalRealm

/-! The saved arguments list is empty. Resolve the target, its
inherited bind method, prototype, length and name. A fresh wrapper
captures that target and the actual Script this value in both modes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

def callee (m : Method) := StringPattern.constructor ++
  [⟨13,key m.name,.object m.target⟩,⟨m.target,key "bind",.object bindFn⟩,
   ⟨m.target,Assign.lengthKey,.primitive (.number (.ofNat m.arity))⟩,
   ⟨m.target,key "name",.primitive (.text m.label)⟩]

def wrapper (m : Method) := BoundProperties.make (some functionPrototype) m.arity 0 m.label

def frame (m : Method) : BoundForward.Binding := ⟨m.target,global,[]⟩

def install (h : World) (m : Method) : Option (ObjectId × World) := do
  guard (RegExpMatch.resolve h (callee m))
  let o ← h.node m.target
  guard (decide (o.prototype = some functionPrototype ∧
    o.own Assign.lengthKey = some (BoundProperties.length m.arity)))
  return h.allocate (wrapper m)

def Installed (h : World) (m : Method) (i : ObjectId) (t : World) :=
  Resolved h (callee m) ∧
    (∃ o, h.node m.target = some o ∧ o.prototype = some functionPrototype ∧
      o.own Assign.lengthKey = some (BoundProperties.length m.arity)) ∧
    h.allocate (wrapper m) = (i,t) ∧ h.node i = none ∧ t.node i = some (wrapper m) ∧
    ∀ strict, frame m = ⟨m.target,(TopLevel.Goal.script strict).thisValue globalId,[]⟩

theorem installed (ok : install h m = some (i,t)) : Installed h m i t := by
  obtain ⟨_,reads,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,metadata,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨resolved (GeneratorMeta.guarded reads),
    ⟨o,found,of_decide_eq_true (GeneratorMeta.guarded metadata)⟩,
    rfl,h.allocate_fresh (wrapper m),h.node_allocate (wrapper m),fun _ => rfl⟩

def bind (m : Method) (name : String) (more : List String) : Option (ObjectId × World) := do
  let t ← declareAll initial (name :: more)
  let (i,u) ← install t m
  let v ← place u (key name) (.object i)
  return (i,v)

def Bound (m : Method) (name : String) (more : List String) (i : ObjectId) (v : World) :=
  ∃ t u, Installed t m i u ∧ ∀ strict, Declared strict initial (name::more) t ∧
    Placed strict u (key name) (.object i) v

theorem bound (ok : bind m name more = some (i,v)) : Bound m name more i v := by
  obtain ⟨t,introVars,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,u⟩,wrapperMade,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,store,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨t,u,installed wrapperMade,fun strict => ⟨declared introVars strict,placed store strict⟩⟩

theorem forwarded (m : Method) (target : BoundForward.Call State)
    (h : World) (self : Objects.Value) (vs : List Objects.Value) :
    (frame m).invoke target h self vs = target h m.target global vs := rfl

end JsProof.Test262.StringBoundGlobal
