import Test262RegExpNewTargetGetter

/-! Conversion of the flags object observes precisely the stored
Boolean. A failed assertion produces no successful execution. -/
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

def signal (p : Program) := binding p.signal (flagValue p.during)

def call (p : Program) (x : Site) (h : World) (fn recv : Objects.Value)
    (args : List Objects.Value) : Option (Outcome State Objects.Value) :=
  if fn = .object x.translate ∧ recv = .object x.flags ∧ args = [] then
    if (signal p).check h then some (.normal (text p.flagText),h) else none
  else none

def methods (p : Program) (x : Site) : Conversion.Operations State :=
  ⟨StringScripts.lookup,fun _ v => decide (v = .object x.translate),call p x⟩

def ops (p : Program) (x : Site) : RegExpConstructor.Ops State :=
  {RegExpCopy.operations x.scope x.old p.source with
   getter := reader p x
   strings.conversion := methods p x}

def primitive (x : Site) : Lookup := ⟨x.flags,StringScripts.primitiveKey,.undef⟩
def method (x : Site) : Lookup := ⟨x.flags,Conversion.toStringKey,.object x.translate⟩
def observedFlag (p : Program) (x : Site) (h : World) :=
  (primitive x).check h && (method x).check h &&
    (signal p).check h && Strings.allowed p.flagText

def Converted (p : Program) (x : Site) (h : World) :=
  (primitive x).Read h ∧ (method x).Read h ∧ (signal p).Read h ∧
    Strings.Coerced (ops p x).strings h (.object x.flags) .string
      (ops p x).strings.codec.asText (.normal p.flagText,h)

theorem converted (ok : observedFlag p x h = true) : Converted p x h := by
  obtain ⟨reads,size⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lookups,status⟩ := Bool.and_eq_true_iff.mp reads
  obtain ⟨sym,fn⟩ := Bool.and_eq_true_iff.mp lookups
  have value : call p x h (.object x.translate) (.object x.flags) [] =
      some (.normal (text p.flagText),h) := by
    rw [call,ite_eq_left ⟨rfl,rfl,rfl⟩,ite_eq_left status]
  have ordinary : Conversion.Ordinary (methods p x) h x.flags .string
      (.normal (text p.flagText),h) :=
    .immediate (.called (out := (.normal (text p.flagText),h))
      (v := .object x.translate) (t := h) (get_iff.mp (Lookup.read fn)) (decide_eq_true rfl) value)
  have exotic : Conversion.Exotic.FromObject (methods p x)
      (ops p x).strings.toPrimitive h x.flags (some .string) (.normal (text p.flagText),h) :=
    .fallback (get_iff.mp (Lookup.read sym)) rfl ordinary
  refine ⟨Lookup.read sym,Lookup.read fn,Lookup.read status,.value exotic ?_⟩
  change (if Strings.allowed p.flagText then some (Objects.Completion.normal p.flagText)
    else none) = _
  rw [ite_eq_left size]

end JsProof.Test262.RegExpNewTarget
