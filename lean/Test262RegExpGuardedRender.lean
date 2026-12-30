import Test262RegExpGuardedMethod
import ObjectRegExpToString

/-! The host premise concerns only the source spelling at the one
printed literal. Recover source, flags and both slashes from ordinary
lookups before using that premise. -/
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
open RegExpConstructor (sourceKey)
open RegExpToString (combine)

def displayed (p : Probe) := combine p.source []
def spelling (render : Render) (p : Probe) := render (original p) = p.source

def nativeSource (i : ObjectId) (p : Probe) : RegExpDisplay.Slots :=
  fun j => if j = i then some (original p) else none

def getters (render : Render) (i : ObjectId) (p : Probe) : Calls State := fun fn recv args h =>
  if fn = StringFlags.accessor then
    (RegExpFlags.run (StringFlags.getter (scope i (original p))) 3 h recv).getD (.typeError,h)
  else
    RegExpDisplay.calls StringFlags.prototype getterId (nativeSource i p) render
      StringScripts.getter fn recv args h

def displayOps (render : Render) (i : ObjectId) (p : Probe) :=
  {ops with getter := getters render i p}

def displayReady (h : World) (i : ObjectId) (p : Probe) :=
  decide (search h i sourceKey 3 = some (some ⟨StringFlags.prototype,
    RegExpDisplay.descriptor getterId⟩)) &&
    (ports (snapshot h) i && Strings.allowed (displayed p))

theorem source (render : Render) (atKey : search h i sourceKey 3 = some
    (some ⟨StringFlags.prototype,RegExpDisplay.descriptor getterId⟩)) :
    Get (getters render i p) h i sourceKey (.object i) 3
      (.normal (text (render (original p))),h) := by
  refine ⟨_,search_iff.mpr atKey,read_iff.mpr ?_⟩
  change getters render i p getterId (.object i) [] h = _
  have slot : nativeSource i p i = some (original p) := by rw [nativeSource,ite_eq_left rfl]
  rw [getters,ite_eq_right (by decide),RegExpDisplay.forwarded,RegExpDisplay.slot slot]
  rfl

theorem flags (render : Render) (hit : ports (snapshot h) i = true) :
    Get (getters render i p) h i Strings.Protocol.flags (.object i) 3
      (.normal (text []),h) := by
  have found := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
  change search h i Strings.Protocol.flags 3 = some (some _) at found
  have read := RegExpFlags.access_iff.mpr (readsFlags (original p) hit)
  change RegExpFlags.access _ _ _ h i _ = some (.normal (text []),h) at read
  rw [RegExpFlags.access,found] at read
  change RegExpFlags.run _ 3 h (.object i) = some (.normal (text []),h) at read
  refine ⟨_,search_iff.mpr found,read_iff.mpr ?_⟩
  change getters render i p StringFlags.accessor (.object i) [] h = _
  rw [getters,ite_eq_left rfl,read]
  rfl

theorem rendered {p : Probe} (ok : displayReady h i p = true) (bound : Text.Representable p.source)
    (format : spelling render p) :
    RegExpToString.Executed (displayOps render i p) h (.object i) (.normal (displayed p),h) := by
  obtain ⟨present,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨routes,valid⟩ := Bool.and_eq_true_iff.mp rest
  have read := source (p := p) render (of_decide_eq_true present)
  unfold spelling at format
  rw [format] at read
  have s := Strings.coerce_iff.mp (Strings.Composition.as_text bound ops.strings h)
  have f := Strings.coerce_iff.mp (Strings.MatchCreation.primitive (s:=[]) rfl ops.strings h)
  exact .normal (.normal read s) (.normal (.normal (flags render routes) f) ⟨valid,rfl⟩)

end JsProof.Test262.RegExpGuarded
