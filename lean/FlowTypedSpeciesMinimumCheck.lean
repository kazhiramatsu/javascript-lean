import FlowTypedSpeciesStart
import Test262TypedSpeciesResizeRun

/-! A shrunk tracking view at offset zero remains valid. The rejection
comes from the positive size request, independent of the content type.
Derive both the reason and the exception from the execution. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesMinimum
open TypedSpecies (Memory Began Failure original initial)
open TypedSpecies (customId resultId projected ops selection sourceBuffer outputBuffer)
open TypedSpeciesResize (stored invoked)
open Objects.TypedArrays (validate)
open Objects.DataViews (Bytes)
open Objects.SpeciesConstructor (Selected)
open TypedSpeciesComposition
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {op : TypedSpecies.Op} {n : Nat}

theorem selected : Selected selection stored 0 (.normal customId,stored) :=
  Objects.SpeciesConstructor.run_iff.mp rfl

theorem constructed (n : Nat) :
    TypedSpecies.construct customId (.size n) stored = some (.normal (.object resultId),invoked) := rfl

theorem accepted (k : Element) :
    validate (TypedSpecies.slots k invoked) (fun _ => .live 0) (.object resultId) =
      .normal (projected k none) := by
  have fit : (projected k none).view.Fits 0 :=
    (Objects.TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)
  exact Objects.TypedArrays.accepted_iff.mpr ⟨_,_,0,rfl,rfl,rfl,fit,rfl⟩

theorem zero (k : Element) : (projected k none).length = some 0 := by
  have fit : (projected k none).view.Fits 0 :=
    (Objects.TypedArrays.tracking_iff rfl).mpr (Nat.zero_le _)
  exact (Objects.TypedArrays.live_length (i := resultId) fit).trans (congrArg some (Nat.zero_div _))

theorem reason_iff :
    Objects.TypedArrays.Species.check k (.size n) (projected k none) = .typeError ↔ 0 < n := by
  constructor
  · intro rejected
    cases n with
    | succ => exact Nat.zero_lt_succ _
    | zero =>
      have enough : Objects.TypedArrays.Species.Sufficient k (.size 0) (projected k none) :=
        ⟨⟨_,zero k,Nat.le_refl _⟩,rfl⟩
      have ok := Objects.TypedArrays.Species.checked (candidate := projected k none) |>.mpr
        ⟨rfl,enough⟩
      cases ok.symm.trans rejected
  · intro need
    exact TypedSpecies.short_result k none _ need (zero k)

theorem insufficient_iff :
    Produced (ops k) (original a k f) (.size n) stored (.typeError,invoked) ↔ 0 < n := by
  have reached : Produced (ops k) (original a k f) (.size n) stored
      (Objects.TypedArrays.Species.check k (.size n) (projected k none),invoked) := by
    have step : Objects.TypedArrays.Species.finish (ops k) k (.size n) (.object resultId) invoked =
        Objects.TypedArrays.Species.check k (.size n) (projected k none) := by
      rw [Objects.TypedArrays.Species.finish]
      change (match validate (TypedSpecies.slots k invoked) (fun _ => .live 0) (.object resultId) with
        | .normal w => Objects.TypedArrays.Species.check k (.size n) w
        | .typeError => .typeError
        | .throwValue x => .throwValue x) = _
      rw [accepted]
    exact .normal selected (.normal (constructed n) (Prod.ext step rfl))
  constructor
  · intro rejected
    exact reason_iff.mp (Prod.mk.inj (Objects.TypedArrays.Species.unique reached rejected)).1
  · intro positive
    rw [reason_iff.mpr positive] at reached
    exact reached

end JsProof.Test262.TypedSpeciesMinimum
