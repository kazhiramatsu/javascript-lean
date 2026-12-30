import Test262RegExpSplitBorrowedRealm

/-! ToString of the unbranded object. No @@toPrimitive hook is
present. The ordinary conversion invokes toString before valueOf. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitBorrowed
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpGroupView (checkArray ComparedTo compared)
open StringMatchIterator (ctor)
open RegExpSplitRealm (initial loan)

def arrow (x : Site) (h : World) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if fn = .object x.fn ∧ receiver = .object x.id ∧ args = [] then
    some (.normal (text x.p.separator),h)
  else none

def operations (x : Site) : Conversion.Operations State :=
  ⟨StringScripts.lookup,fun _ v => decide (v = .object x.fn),arrow x⟩

def intrinsic (x : Site) : RegExpConstructor.Ops State :=
  {RegExpTextSeparator.intrinsic {} x.id x.p.source with
    original := fun _ => none, strings.conversion := operations x}

def primitive (x : Site) : Lookup := ⟨x.id,StringScripts.primitiveKey,.undef⟩
def method (x : Site) : Lookup := ⟨x.id,Conversion.toStringKey,.object x.fn⟩

def converts (x : Site) (h : World) :=
  Strings.allowed x.p.separator && (primitive x).check h && (method x).check h

structure Converted (x : Site) (h : World) : Prop where
  hook : (primitive x).Read h
  property : (method x).Read h
  called : arrow x h (.object x.fn) (.object x.id) [] = some (.normal (text x.p.separator),h)
  cast : RegExpConstructor.Converted (intrinsic x) h (.object x.id) (.normal x.p.separator,h)

theorem converted (ok : converts x h = true) : Converted x h := by
  obtain ⟨both,path⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,noHook⟩ := Bool.and_eq_true_iff.mp both
  have sym := Lookup.read noHook
  have fn := Lookup.read path
  have ran : arrow x h (.object x.fn) (.object x.id) [] =
      some (.normal (text x.p.separator),h) := by
    rw [arrow,ite_eq_left ⟨rfl,rfl,rfl⟩]
  have ordinary : Conversion.Ordinary (operations x) h x.id .string
      (.normal (text x.p.separator),h) :=
    .immediate (.called (out := (.normal (text x.p.separator),h))
      (v := .object x.fn) (t := h) (get_iff.mp fn) (decide_eq_true rfl) ran)
  have prim : Conversion.Exotic.FromObject (operations x)
      (intrinsic x).strings.toPrimitive h x.id (some .string)
      (.normal (text x.p.separator),h) :=
    .fallback (get_iff.mp sym) rfl ordinary
  refine ⟨sym,fn,ran,?_⟩
  change Strings.Coerced (intrinsic x).strings h (.object x.id) .string
    (intrinsic x).strings.codec.asText (.normal x.p.separator,h)
  refine .value prim ?_
  change (if Strings.allowed x.p.separator then some (Objects.Completion.normal x.p.separator)
    else none) = _
  rw [ite_eq_left small]

end JsProof.Test262.RegExpSplitBorrowed
