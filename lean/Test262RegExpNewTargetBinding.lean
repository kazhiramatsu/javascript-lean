import Test262RegExpNewTargetValues

/-! Evaluation of Object.defineProperty's callee precedes the
anonymous ordinary function expression and bind(null). The fresh
bound function has no own prototype property. -/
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
open ClassDefinition (Callable Constructible)

def targetFn (i : ObjectId) := GeneratorMeta.fn functionPrototype "" 0
  [GeneratorMeta.link (i+1) true]
def targetPrototype (i : ObjectId) :=
  proto 0 [GeneratorMeta.hidden "constructor" (.object i) true]
def bindPath (i : ObjectId) : Lookup := ⟨i,key "bind",.object bindId⟩
def captures (i : ObjectId) : BoundForward.Binding := ⟨i,.primitive .null,[]⟩

def bind (h : World) : Option (ObjectId × ObjectId × World) := do
  guard (resolve h RegExpStrictReset.paths)
  let (i,t) := h.allocate (targetFn h.nodes.length)
  let (_,u) := t.allocate (targetPrototype i)
  guard ((bindPath i).check u)
  let (.normal j,v) ← BoundMetadata.bind getter i (captures i).args.length u | none
  let b ← v.node j
  guard ((b.own RegExpConstructor.protoKey).isNone)
  return (i,j,v)

def Bound (h : World) (i j : ObjectId) (v : World) :=
  Resolved h RegExpStrictReset.paths ∧
  ∃ t u b, h.allocate (targetFn i) = (i,t) ∧ t.allocate (targetPrototype i) = (i+1,u) ∧
    (bindPath i).Read u ∧ BoundMetadata.Bound getter i 0 u (.normal j,v) ∧
    j = u.nodes.length ∧ v.node j = some b ∧ b.own RegExpConstructor.protoKey = none ∧
    (captures i).receiver = Objects.Value.primitive .null ∧ Constructible (.bound .ordinary)

theorem bound (ok : bind h = some (i,j,v)) : Bound h i j v := by
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,run,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    obtain ⟨o,seen,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,missing,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    have absent := GeneratorMeta.guarded missing
    have evidence := BoundMetadata.bind_iff.mp run
    refine ⟨resolved (GeneratorMeta.guarded read),_,_,o,rfl,?_,
      Lookup.read (GeneratorMeta.guarded method),evidence,(BoundMetadata.normal evidence).1,
      seen,?_,rfl,.bound .ordinary⟩
    · exact Prod.ext (List.length_append) rfl
    · cases eq : o.own RegExpConstructor.protoKey with
      | none => rfl
      | some => rw [eq] at absent;cases absent
  next => cases rest

end JsProof.Test262.RegExpNewTarget
