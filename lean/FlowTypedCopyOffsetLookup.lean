import FlowTypedCopyOffsetView
import FlowTypedRangeLookup
import FlowTypedViewValidation

/-! Resolve the inherited method using the second receiver. Dispatch
and validation both consult the store with both slots installed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (Program base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open TypedArrayFamily (address projection)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayBrandComposition (applied applied_eq)
open Flow.Linear (effect)

def read (e : Element) (fn : Objects.Calls Unit) :=
  Flow.OrdinaryAccess.get (dispatch fn) (address .prototype e)
    (TypedArrayProperties.propertyKey (.named "copyWithin")) receiver 2

def Resolved (n : Nat) (e : Element) (f : Factory) :=
  let b := heap n e f
  let proto := projection e .prototype (.named "copyWithin")
  b.slots targetId = some (record n e f).view ∧
  b.slots (targetId+1) = some (second n e f).view ∧
  (record n e f).view.buffer = (second n e f).view.buffer ∧
  (∀ fn, Trace (read e fn) proto (.normal (.object TypedRange.method.id)) proto) ∧
  (∀ args, effect (applied (.object TypedRange.method.id) receiver args) b =
    effect (TypedArrayBrandComposition.method receiver args .validate) b) ∧
  Trace (Flow.TypedValidation.enter b.slots b.load receiver) () (.normal (second n e f)) ()

theorem resolved_iff : Resolved n e f ↔ TypedCopyOffset.Resolved n e f := by
  let proto := projection e .prototype (.named "copyWithin")
  let b := heap n e f
  have read_iff (fn : Objects.Calls Unit) :
      Trace (read e fn) proto (.normal (.object TypedRange.method.id)) proto ↔
      Objects.Get fn proto (address .prototype e)
        (TypedArrayProperties.propertyKey (.named "copyWithin")) receiver 2
        (.normal (.object TypedRange.method.id),proto) := by
    rw [read,Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (dispatches fn),Objects.get_iff]
  have call_iff (args) :
      effect (applied (.object TypedRange.method.id) receiver args) b =
        effect (TypedArrayBrandComposition.method receiver args .validate) b ↔
      TypedArrayBrands.call b (.object TypedRange.method.id) receiver args =
        TypedArrayBrands.enter b receiver args .validate := by
    rw [applied_eq,TypedArrayBrandComposition.method_eq]
    cases TypedArrayBrands.call b (.object TypedRange.method.id) receiver args <;>
      cases TypedArrayBrands.enter b receiver args .validate <;>
      simp only [Option.bind_eq_bind,Option.bind_none,Option.bind_some,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,and_true] <;>
      exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad⟩
  constructor
  · rintro ⟨a,u,v,r,d,g⟩
    exact ⟨a,u,v,(forall_congr' read_iff).mp r,(forall_congr' call_iff).mp d,
      Flow.TypedValidation.enter_iff.mp g⟩
  · intro h
    exact ⟨h.original,h.window,h.common,(forall_congr' read_iff).mpr h.lookup,
      (forall_congr' call_iff).mpr h.dispatch,Flow.TypedValidation.enter_iff.mpr h.valid⟩

end JsProof.Test262.TypedCopyOffsetComposition
