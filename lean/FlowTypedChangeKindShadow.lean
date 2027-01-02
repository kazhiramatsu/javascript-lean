import Test262TypedChangeKind
import FlowTypedSpeciesEdit
import FlowTypedSetSlotsGetter

/-! Compare the hypothetical species lookup with copying by intrinsic.
Reading the poisoned constructor has a visible trace. Installing it
alone leaves the getter call log empty. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKindComposition
open TypedChangeKind
open TypedArrayFamily (Family Factory Features address)
open TypedSpecies (State Memory symbol customId resultId call)
open Objects.SpeciesConstructor (ctorKey)
open Objects.TypedArrays (Element)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {o : Override} {e : Element} {f : Factory} {le : Bool}
  {h : Memory} {n : Nat} {r : TypedChange.Row}
open TypedSetSlotsComposition (put put_iff)
open TypedSpeciesComposition (edit edit_iff)

def Alternative (h : Memory) : Override → Prop
  | .other => TypedIntrinsic.Read call h 0 ctorKey 4 (.normal (.object customId)) h
  | .holder => Trace (put symbol (.full (.data (.object customId) true true true))) {} () speciesBox ∧
    TypedIntrinsic.Read call h 0 ctorKey 4 (.normal (.object 3)) h ∧
    TypedIntrinsic.Read call h 3 symbol 4 (.normal (.object customId)) h
  | .poison => TypedIntrinsic.Read call h 0 ctorKey 4
      (.throwValue TypedSpecies.error) {h with extra:={calls:=[⟨5,.object 0,[]⟩]}}

theorem alternative_iff : Alternative h o ↔ Exposes h o := by
  cases o with
  | other | poison => exact TypedIntrinsic.trace_iff
  | holder => exact and_congr put_iff (and_congr TypedIntrinsic.trace_iff TypedIntrinsic.trace_iff)

def Configured (o : Override) :=
  TypedArrayIndex.Classified ctorKey .ordinary ∧ Trace (edit o.change) o.before () o.after ∧
  o.after.extra.calls = [] ∧ Alternative o.after o

theorem configured_iff : Configured o ↔ Edited o := by
  rw [Configured,alternative_iff,Trace,Flow.VM.execution_iff,edit_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ok =>
    ⟨ok.ordinary,ok.assignment,ok.silent,ok.observable⟩⟩

end JsProof.Test262.TypedChangeKindComposition
