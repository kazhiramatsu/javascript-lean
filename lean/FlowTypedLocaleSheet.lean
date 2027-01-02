import FlowTypedLocaleHooks
import FlowTypedWindowLookup
import FlowTypedCallbackInit

/-! The method lookup and the byte image use the same family, element
and factory. Keep the image available to capture and cross-view checks. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleComposition
open TypedLocale
open TypedSpecies (Input)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V str)
open Values (Text)
variable {p : TypedLocale.Program} {a : Input} {e : Element} {f : Factory} {le : Bool}
  {mem : Bytes} {s : Snapshot} {h t : Memory} {x : Hook}
open TypedWindowComposition (Across across_iff)
open TypedRangeComposition (Linked member member_iff)
open TypedFill (Initialized initialized_iff)
abbrev Check := Element → Factory → Bool → Snapshot → Prop

def lookup (e : Element) (_ : Factory) : Code Unit Unit :=
  member "toLocaleString" standard e

def SiteChecks (a : Input) (test : Check) (e : Element) (f : Factory) :=
  Linked "toLocaleString" standard (a.sample.request.layout e f) (a.sample.record e f).capacity ∧
    ∀ le, ∃ mem, Initialized a.sample e f le mem ∧ test e f le (a.sample.snapshot e f le mem)

def Source (a : Input) (test : Check) (e : Element) (f : Factory) :=
  TypedRange.Lookup "toLocaleString" standard (a.sample.request.layout e f)
      (a.sample.record e f).capacity ∧
    ∀ le, ∃ mem, TypedArrayIndex.Prepared a.sample e f le mem ∧
      test e f le (a.sample.snapshot e f le mem)

theorem site_iff {test : Check} :
    (Trace (lookup e f) () () () ∧ SiteChecks a test e f) ↔ Source a test e f := by
  constructor
  · rintro ⟨found,link,all⟩
    refine ⟨member_iff.mp ⟨found,link⟩,fun le => ?_⟩
    obtain ⟨mem,ready,ran⟩ := all le
    exact ⟨mem,initialized_iff.mp ready,ran⟩
  · rintro ⟨access,all⟩
    obtain ⟨found,link⟩ := member_iff.mpr access
    refine ⟨found,link,fun le => ?_⟩
    obtain ⟨mem,ready,ran⟩ := all le
    exact ⟨mem,initialized_iff.mpr ready,ran⟩

def Sheet (a : Input) (test : Check) := Across a.family lookup (SiteChecks a test)

theorem sheet_iff {test : Check} {visit : Element → Factory → Prop}
    (ok : ∀ e f, Source a test e f ↔ visit e f) :
    Sheet a test ↔ TypedWindow.Roster a.family visit :=
  across_iff (fun e f => site_iff.trans (ok e f))

end JsProof.Test262.TypedLocaleComposition
