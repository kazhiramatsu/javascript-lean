import Test262RegExpFactoryRenderingObject

/-! The intrinsic call with a non-RegExp argument falls through to
the same allocation and initialization as a construct expression.
The undefined flags of the null case normalize to the empty text. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpFactoryRendering
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpDisplay (Render Original)
open RegExpReplacementRendering (compact grouped install validPair paired Pair)
open RegExpConstructor (raw ready protoKey sourceKey Converted Initialized)
open RegExpTemplate (text)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)
open RegExpContext (Literal)

def resultId (h : World) (a : Argument) := (before h a).nodes.length
def finalHeap (h : World) (a : Argument) :=
  ((before h a).allocate StringFlags.literal).2

def create (h : World) (a : Argument) : Option Literal := do
  if RegExpModifier.ctorName.check h && (routes h a && (bound a &&
      RegExpTemplate.baseRef.check (before h a))) then
    let p ← a.compute
    if validPair a.original p then some p else none
  else none

def OutputAt (h : World) (a : Argument) :=
  (Completion.normal (ready (resultId h a) a.pattern a.flags), finalHeap h a)

def Allocated (h : World) (a : Argument) :=
  RegExpConstructor.Constructed (factory h a) a.flags (a.input h)
    (before h a) (OutputAt h a)

def Argument.flagsValue (a : Argument) : Objects.Value :=
  if a.call then text a.flags else .primitive .undef

structure Created (h : World) (a : Argument) (p : Literal) : Prop where
  callee : RegExpModifier.ctorName.Read h
  argument : ∀ s f, a = .converter s f → ObjectInput h s f
  isRegExp : NotMatcher h a
  noEarlyReturn : a.call = true → NotMatcher h a
  flags : Converted (factory h a) (rawState h a) a.flagsValue
    (.normal a.flags,rawState h a)
  underlying : Allocated h a
  objectPath : ∀ s f, a = .converter s f →
    RegExpConstructor.Built (factory h a) (before h a) h.nodes.length a.flags (OutputAt h a)
  compiled : a.compute = some p
  renders : Pair a.original p

theorem created (ok : create h a = some p) : Created h a p := by
  unfold create at ok
  split at ok
  next good =>
    obtain ⟨callee,rest⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨observed,others⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨bounded,base⟩ := Bool.and_eq_true_iff.mp others
    obtain ⟨q,compiled,last⟩ := bind_some_iff.mp ok
    split at last
    next pair =>
      cases last
      have first := converted observed bounded
      have second := Strings.coerce_iff.mp (Strings.MatchCreation.primitive
        (Bool.and_eq_true_iff.mp bounded).2 (factory h a).strings (rawState h a))
      have accepted : (factory h a).accepts a.pattern a.flags = true := by
        change a.compute.isSome = true
        rw [compiled];rfl
      have allocated : Allocated h a := by
        refine .normal (Lookup.read base) ⟨rfl,(before h a).allocate_fresh _,
          (before h a).node_allocate _,?_⟩
        exact .normal (a := a.pattern) first (.normal second
          ⟨accepted,.normal (RegExpConstructor.set_zero (before h a) StringFlags.prototype getter 2) rfl⟩)
      refine ⟨Lookup.read callee,?_,notMatcher observed,fun _ => notMatcher observed,
        ?_,allocated,?_,compiled,paired pair⟩
      · intro s f eq
        subst a
        exact object_input observed
      · cases a with
        | saved | converter => exact second
        | nullish => exact RegExpConstructor.convert_iff.mp rfl
      · intro s f eq
        subst a
        exact .normal (notMatcher observed) (.normal rfl allocated)
    next => cases last
  next => cases ok

end JsProof.Test262.RegExpFactoryRendering
