import Test262RegExpHierarchyRealm

/-! Object.prototype.toString uses the original receiver's internal
slots, not its inherited properties. The assigned method shadows the
RegExp prototype method. Its own @@toStringTag lookup still runs. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpHierarchy
open Objects
open StringScripts (World State getter)
open StringFlags (prototype)
open RegExpMatch (Lookup)
open RegExpMatchReject (put written)
open Tagging (surround ascii)

def classify (scope : StringFlags.Scope) : Tagging.Operations State where
  realm := RegExpKind.boxing
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots _ i := {regExpMatcher := (StringFlags.original scope i).isSome}
  get h i k recv := Objects.get getter h i k recv 3

def reassigned : World :=
  (put sample.heap sample.id Conversion.toStringKey (.object objectMethod)).getD sample.heap

def converted (scope : StringFlags.Scope) (h : World) (i : ObjectId) (s : String) :=
  Tagging.Describes (classify scope) h (.object i) (.normal (surround (ascii s)),h)

structure Borrowed : Prop where
  setup : Created
  method : toStringRef.Read sample.heap
  inherited : Search sample.heap sample.id Conversion.toStringKey 3
    (some ⟨prototype,BoxedBrand.link regExpMethod⟩)
  shadow : Objects.Set getter sample.heap sample.id Conversion.toStringKey (.object objectMethod)
    (.object sample.id) 3 (.normal true,reassigned)
  owned : Search reassigned sample.id Conversion.toStringKey 3
    (some ⟨sample.id,.data (.object objectMethod) true true true⟩)
  read : (Lookup.mk sample.id Conversion.toStringKey (.object objectMethod)).Read reassigned
  custom : (Lookup.mk sample.id Tagging.tagKey .undef).Read reassigned
  invocation : converted actual.2.scope reassigned sample.id "RegExp"

theorem borrowed : Borrowed :=
  ⟨created,toStringRef.read rfl,search_iff.mpr rfl,written rfl,
    search_iff.mpr rfl,Lookup.read rfl,Lookup.read rfl,Tagging.sound rfl⟩

theorem borrowed_prototype :
    Installed ∧ (Lookup.mk prototype Tagging.tagKey .undef).Read initial.heap ∧
    converted initial.scope initial.heap prototype "Object" :=
  ⟨installed,Lookup.read rfl,Tagging.sound rfl⟩

theorem tags_differ : surround (ascii "Object") ≠ surround (ascii "RegExp") := by decide

end JsProof.Test262.RegExpHierarchy
