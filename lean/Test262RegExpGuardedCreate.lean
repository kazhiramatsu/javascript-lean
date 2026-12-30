import Test262RegExpGuardedRender

/-! Addition with an empty string first performs ToPrimitive with the
default hint. The boxed valueOf result forces the second lookup. The
subsequent primitive match misses @@match before RegExpCreate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)
open RegExpExec (execKey lastKey)
open RegExpDisplay (Original Render)
open Objects.RegExpContext.Entry (dispatch)
open StringMatchIterator (builtinExec)
open RegExpRecompile (scope ports readsFlags)
open PrimitiveHome (key)
open Conversion (valueOfKey toStringKey)
open RegExpConstructor (raw Initialized)

def exoticKey := Symbols.Constant.toPrimitive.id

def conversions (render : Render) (i : ObjectId) (p : Probe) : Conversion.Operations State where
  get h j k := Objects.get StringScripts.getter h j k (.object j) 3
  callable _ v := decide (v = .object 2 ∨ v = .object displayId)
  call h fn self _ :=
    if fn = .object 2 then some (.normal self,h)
    else if fn = .object displayId then
      (RegExpToString.run (displayOps render i p) h self).map (Outcome.map text)
    else none

def conversionCheck (h : World) (i : ObjectId) (p : Probe) :=
  (decide (search h i (.symbol exoticKey) 3 = some none) && field h i valueOfKey (.object 2)) &&
    (field h i toStringKey (.object displayId) && displayReady h i p)

theorem converted (ok : conversionCheck h i p = true) (bound : Text.Representable p.source)
    (format : spelling render p) :
    Conversion.Exotic.FromObject (conversions render i p) exoticKey h i none
      (.normal (text (displayed p)),h) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨absent,first⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨second,used⟩ := Bool.and_eq_true_iff.mp b
  have showText := RegExpToString.run_iff.mpr (rendered used bound format)
  refine .fallback (method:=.primitive .undef) (t:=h)
    (get_iff.mp ⟨_,search_iff.mpr (of_decide_eq_true absent),read_iff.mpr rfl⟩) rfl ?_
  refine .fallback (second := (.normal (some (text (displayed p))),h))
    (.called (v:=.object 2) (out:=(.normal (.object i),h))
      (get_iff.mp (data _ first)) rfl rfl) ?_
  refine .called (v:=.object displayId) (out:=(.normal (text (displayed p)),h))
    (get_iff.mp (data _ second)) rfl ?_
  change (RegExpToString.run (displayOps render i p) h (.object i)).map (Outcome.map text) = _
  rw [showText]
  rfl

def factory (p : Probe) :=
  {RegExpTemplate.factory with accepts := fun s f => decide (s = displayed p ∧ f = []) && p.valid}

def Born (p : Probe) (h : World) (i : ObjectId) (out : World) :=
  Initialized (factory p) (h.allocate (raw StringFlags.prototype)).2 i
    (text (displayed p)) [] (.normal (RegExpConstructor.ready i (displayed p) []),out)

theorem born {p : Probe} (ok : p.valid = true) (allowed : Strings.allowed (displayed p) = true)
    (h : World) : Born p h h.nodes.length (h.allocate StringFlags.literal).2 := by
  have accepts : (factory p).accepts (displayed p) [] = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,ok⟩
  let t := (h.allocate (raw StringFlags.prototype)).2
  have first := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive allowed (factory p).strings t)
  have second := Strings.coerce_iff.mp
    (Strings.MatchCreation.primitive (s := []) rfl (factory p).strings t)
  have init := RegExpConstructor.set_zero h StringFlags.prototype StringScripts.getter 2
  exact .normal (a := displayed p) first (.normal second ⟨accepts,.normal init rfl⟩)

end JsProof.Test262.RegExpGuarded
