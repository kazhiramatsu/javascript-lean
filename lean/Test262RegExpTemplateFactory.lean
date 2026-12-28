import Test262RegExpTemplateRealm
import ObjectRegExpAllocation
import ObjectStringMatchAllNull

/-! Both literal evaluation and construction allocate through the
intrinsic prototype. Construction from two primitive Strings first
resolves the global and tests IsRegExp on its pattern argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplate
open Objects
open Values (Text)
open StringScripts (State World getter)
open RegExpConstructor (protoKey raw ready Initialized)
open RegExpMatch (Lookup resolve Resolved resolved)
open StringFlags (prototype)
open StringMatchIterator (ctor)

def factory : RegExpConstructor.Ops State :=
  ⟨(StringFlags.ops {}).strings,ctor,prototype,getter,getter,3,fun _ => none,
    fun s f => (RegExpLabel.compile s f).isSome⟩

def globalRef : Lookup := ⟨RegExpIterator.globalId,PrimitiveHome.key "RegExp",.object ctor⟩
def baseRef : Lookup := ⟨ctor,protoKey,.object prototype⟩
def path (direct : Bool) := if direct then [baseRef] else [globalRef,baseRef]

def create (direct : Bool) (s f : Text) (h : World) : Option (Frame × World) := do
  if resolve h (path direct) && Strings.allowed s && Strings.allowed f then
    let p ← RegExpLabel.compile s f
    let (j,t) := h.allocate StringFlags.literal
    return (⟨j,s,f,p⟩,t)
  else none

structure Created (direct : Bool) (s f : Text) (h : World) (x : Frame) (t : World) : Prop where
  references : Resolved h (path direct)
  primitive : factory.strings.isRegExp h (text s) = some (.normal false,h)
  fresh : h.node x.id = none
  object : t.node x.id = some StringFlags.literal
  newTarget : h.allocate StringFlags.literal = (x.id,t)
  complete : Initialized factory (h.allocate (raw prototype)).2 x.id (text s) f
    (.normal (ready x.id s f),t)
  inputs : x.source = s ∧ x.flags = f
  code : RegExpLabel.compile s f = some x.pattern

theorem created (ok : create direct s f h = some (x,t)) :
    Created direct s f h x t := by
  unfold create at ok
  split at ok
  next good =>
    obtain ⟨base,validF⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨seen,validS⟩ := Bool.and_eq_true_iff.mp base
    obtain ⟨p,compiled,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    refine ⟨resolved seen,rfl,h.allocate_fresh StringFlags.literal,h.node_allocate StringFlags.literal,rfl,?_,⟨rfl,rfl⟩,compiled⟩
    have allowed : factory.accepts s f = true := by dsimp only [factory];rw [compiled];rfl
    have first := Strings.coerce_iff.mp
      (Strings.MatchCreation.primitive validS factory.strings (h.allocate (raw prototype)).2)
    have second := Strings.coerce_iff.mp
      (Strings.MatchCreation.primitive validF factory.strings (h.allocate (raw prototype)).2)
    exact .normal (a := s) first (.normal second
      ⟨allowed,.normal (RegExpConstructor.set_zero h prototype getter 2) rfl⟩)
  next => cases ok

end JsProof.Test262.RegExpTemplate

