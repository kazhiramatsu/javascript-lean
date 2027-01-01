import FlowTypedCallbackVisit

/-! For map and filter the staged target is a fresh allocation. Fill the
output from zero in this element format, preserving the two allocation
phases encoded by the returned target. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open Flow.Callback.Typed (walk Trace)
variable {p : TypedCallback.Program} {mode little half : Bool} {c : Call} {k : Element}
  {f : Factory} {mem : Objects.DataViews.Bytes} {out : Trail Log}
  {dest : TypedCallback.Target}
open TypedArrayStates (targetId bufferId)
open Objects.DataViews (zeros)

def Output (k : Element) (le : Bool) (xs : ByteConversions.Column) :=
  xs.length ≤ 4096 ∧
    ∃ bytes, DataViewFlow.Trace (TypedFill.fill (fresh k xs.length) le 0 xs) zeros () bytes

theorem output_iff {xs : ByteConversions.Column} :
    Output k little xs ↔ TypedCallback.Realized k little xs := by
  constructor
  · rintro ⟨size,bytes,writes⟩
    refine ⟨size,⟨show sinkId ≠ targetId by decide, show sinkId+1 ≠ bufferId by decide⟩,
      ?_,bytes,TypedFill.filled writes⟩
    have fits : (fresh k xs.length).view.Fits (xs.length*k.bytes) :=
      (Objects.TypedArrays.fixed_iff (count:=xs.length) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))
    exact Objects.TypedArrays.live_length fits
  · rintro ⟨size,_,_,bytes,cells⟩
    obtain ⟨target,ran,_⟩ := TypedFill.canonical cells
    exact ⟨size,target,ran⟩

def Sink (k : Element) (le : Bool) : TypedCallback.Target → Prop
  | .none => True
  | .before xs | .after xs => Output k le xs

theorem sink_iff : Sink k little dest ↔ dest.Real k little := by
  cases dest with
  | none => exact Iff.rfl
  | before | after => exact output_iff

theorem outputs (visit : Visit p mode little f k) (member : c ∈ p.calls) :
    ∃ bytes result target, TypedFill.Initialized p.sample k f little bytes ∧
      Checked p mode c k f little bytes result target ∧ Sink k little target := by
  obtain ⟨bytes,ready,_,calls⟩ := visit
  obtain ⟨_,result,target,ran,real⟩ := calls_iff.mp calls c member
  exact ⟨bytes,result,target,ready,ran,sink_iff.mpr real⟩

end JsProof.Test262.TypedCallbackComposition
