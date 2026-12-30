import Test262RegExpNewTargetBinding

/-! The attribute object has one enumerable method named get. Decode
it using ToPropertyDescriptor and ordinary DefineOwnProperty. Observe
the resulting getter with both default attributes false. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)

def attr (id : ObjectId) := proto 0 [(key "get",.fresh (.object id))]
def accessor (id : ObjectId) := Objects.Descriptor.accessor (some id) none false false
def callable (id : ObjectId) : Objects.Properties.Hooks State :=
  ⟨getter,fun _ i => decide (i = id)⟩
def getMethod := GeneratorMeta.fn functionPrototype "get" 0

def define (h : World) (i : ObjectId) : Option (ObjectId × World) := do
  let (a,t) := h.allocate (proto 0)
  let (g,u) := t.allocate getMethod
  let v := u.setNode a (attr g)
  let (.normal (.object j),w) ← Objects.Properties.defineProperty .object (callable g) v 3
    (.object i) RegExpConstructor.protoKey (.object a) | none
  guard (decide (j = i))
  let o ← w.node i
  guard (decide (o.own RegExpConstructor.protoKey = some (accessor g)))
  return (g,w)

def Defined (h : World) (i g : ObjectId) (w : World) :=
  ∃ a t u v d r before after,
    h.allocate (proto 0) = (a,t) ∧ t.allocate getMethod = (g,u) ∧
    u.setNode a (attr g) = v ∧
    Objects.Properties.toDescriptor (callable g) v 3 (.object a) = some (.normal d,r) ∧
    d.valid = true ∧ r.node i = some before ∧
    Objects.Properties.Applied before RegExpConstructor.protoKey d after ∧
    w.node i = some after ∧ after.own RegExpConstructor.protoKey = some (accessor g) ∧
    w = r.setNode i after

theorem defined (ok : define h i = some (g,w)) : Defined h i g w := by
  obtain ⟨_,run,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next =>
    obtain ⟨_,same,b⟩ := Assign.bind_some_iff.mp rest
    cases of_decide_eq_true (GeneratorMeta.guarded same)
    obtain ⟨o,atTarget,c⟩ := Assign.bind_some_iff.mp b
    obtain ⟨_,descriptor,last⟩ := Assign.bind_some_iff.mp c
    cases last
    obtain ⟨d,t,old,new,conv,valid,source,applied,actual,equal⟩ :=
      Objects.Properties.successful_definition run
    have same := Option.some.inj (actual.symm.trans atTarget)
    subst o
    exact ⟨_,_,_,_,d,t,old,new,rfl,rfl,rfl,conv,valid,source,applied,actual,
      of_decide_eq_true (GeneratorMeta.guarded descriptor),equal⟩
  next => cases rest

end JsProof.Test262.RegExpNewTarget
