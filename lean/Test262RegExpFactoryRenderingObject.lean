import Test262RegExpFactoryRenderingKinds

/-! The ordinary argument has no [[RegExpMatcher]] and no @@match.
Its own function is called with the actual argument object and no
arguments during RegExpInitialize, after allocation of the raw result. -/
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

def target (h : World) : Lookup :=
  ⟨h.nodes.length,Conversion.toStringKey,.object (callback h)⟩

def hook := Key.symbol Symbols.Constant.toPrimitive.id

def routes (h : World) (a : Argument) :=
  match a with
  | .converter .. =>
    decide (search (before h a) h.nodes.length StringScripts.matchKey 3 = some none) &&
    (decide (search (rawState h a) h.nodes.length hook 3 = some none) &&
      (target h).check (rawState h a))
  | _ => true

structure ObjectInput (h : World) (s f : Text) : Prop where
  fresh : h.node h.nodes.length = none
  copied : Get getter (record h) h.nodes.length StringScripts.matchKey (.object h.nodes.length) 3
    (.normal (.primitive .undef),record h)
  absent : Get getter (rawState h (.converter s f)) h.nodes.length hook
    (.object h.nodes.length) 3 (.normal (.primitive .undef),rawState h (.converter s f))
  selected : (target h).Read (rawState h (.converter s f))
  called : Conversion.Exotic.FromObject (primitive h (.converter s f))
    Symbols.Constant.toPrimitive.id (rawState h (.converter s f)) h.nodes.length
    (some .string) (.normal (text s),rawState h (.converter s f))

theorem object_input (ok : routes h (.converter s f) = true) : ObjectInput h s f := by
  obtain ⟨absent,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hookMiss,hit⟩ := Bool.and_eq_true_iff.mp rest
  have selected := Lookup.read hit
  let t := rawState h (.converter s f)
  have miss : Get getter t h.nodes.length hook (.object h.nodes.length) 3
      (.normal (.primitive .undef),t) :=
    ⟨_,search_iff.mpr (of_decide_eq_true hookMiss),read_iff.mpr rfl⟩
  refine ⟨h.allocate_fresh literal,
    ⟨_,search_iff.mpr (of_decide_eq_true absent),read_iff.mpr rfl⟩,miss,selected,?_⟩
  refine .fallback (method:=.primitive .undef) (t:=t) (get_iff.mp miss) rfl ?_
  refine .immediate (.called (v:=.object (callback h)) (out:=(.normal (text s),t))
    (get_iff.mp selected) (decide_eq_true rfl) ?_)
  exact ite_eq_left ⟨rfl,rfl,rfl⟩

def NotMatcher (h : World) (a : Argument) :=
  (operations h a).isRegExp (before h a) (a.input h) = some (.normal false,before h a)

theorem notMatcher (ok : routes h a = true) : NotMatcher h a := by
  cases a with
  | saved | nullish => rfl
  | converter s f =>
    have found := get_iff.mp (object_input ok).copied
    change StringScripts.lookup (record h) h.nodes.length StringScripts.matchKey = _ at found
    change StringScripts.isRegExp (fun _ _ => false) (record h) (.object h.nodes.length) = _
    rw [StringScripts.isRegExp,found]
    rfl

theorem converted (ok : routes h a = true) (valid : bound a = true) :
    Converted (factory h a) (rawState h a) (a.input h)
      (.normal a.pattern,rawState h a) := by
  have size := (Bool.and_eq_true_iff.mp valid).1
  cases a with
  | nullish => exact RegExpConstructor.convert_iff.mp rfl
  | saved s f =>
    exact Strings.coerce_iff.mp (Strings.MatchCreation.primitive size _ _)
  | converter s f =>
    refine Strings.Coerced.value (x:=text s) (object_input ok).called ?_
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    exact ite_eq_left size

end JsProof.Test262.RegExpFactoryRendering
