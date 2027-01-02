import FlowTypedWithResizeLayout
import FlowLinearFetch
import FlowTypedSetStoreHistory

/-! The draft abrupt path commits element zero. Element one is no
longer available after shrinking, so its BigInt conversion fails
before a second write. Preserve the exact history at the cut. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResizeComposition
open TypedWithResize
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Admits Update replay)
open TypedArrayStates (targetId bufferId target)
open TypedTracking (Shape snap layout witness)
open TypedSetGate (isBig)
open GeneratorMeta (V)
open Flow.Linear (Code effect require)
open Flow.TypedRanges (Decision)
open DataViewFlow (Trace)
variable {a : TypedWithResize.Profile} {p : TypedWithResize.Program} {q : Decision}
  {e : Element} {le : Bool} {mem : Bytes} {log : Objects.DataViews.History}
open Values (Datum)
open TypedWithComposition (copy copy_iff takeAt take_iff)
open TypedSpeciesDefault (fresh)
open TypedSetStoreComposition (assertResult assert_iff)
open Flow.Linear (ask ask_iff fetch fetch_done require_iff)
variable {src : Snapshot} {v : Datum}

def first (src : Snapshot) (v : Datum) :=
  assertResult (copy src (fresh src.record.view.element 3) src.little 0 v 0 1) [v]

theorem first_iff : Trace (first src v) [] () log ↔
    TypedColumn.Writes (fresh src.record.view.element 3) src.little 0 [v] [v] [] log := by
  rw [first,assert_iff,copy_iff]
  constructor
  · intro ran
    cases ran with
    | next taken written stop =>
      cases stop
      cases taken with
      | replacement => exact written
      | original bad => exact False.elim (bad rfl)
  · intro write
    exact .next (.replacement rfl) write .stop

def interrupted (src : Snapshot) (v : Datum) :
    Code Objects.DataViews.History (Objects.Completion Datum) :=
  (first src v).bind fun _ =>
    ask (takeAt src 0 v 1) fun missing =>
      require (missing = .undef) <|
        fetch (TypedArrayWrite.scalar (TypedArrayWrite.isBig src.record.view.element) missing) .done

theorem interrupted_iff : Trace (interrupted src v) [] .typeError log ↔
    Trace (first src v) [] () log ∧ TypedWith.Take src 0 v 1 .undef ∧
    TypedArrayWrite.scalar (TypedArrayWrite.isBig src.record.view.element) .undef = some .typeError := by
  rw [interrupted,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,mid,stored,next⟩
    obtain ⟨x,taken,converted⟩ := ask_iff.mp next
    obtain ⟨rfl,failed⟩ := require_iff.mp converted
    obtain ⟨scalar,rfl⟩ := fetch_done.mp failed
    exact ⟨Flow.VM.execution_iff.mpr stored,take_iff.mp taken,scalar⟩
  · rintro ⟨stored,taken,failed⟩
    exact ⟨(),_,Flow.VM.execution_iff.mp stored,ask_iff.mpr ⟨_,take_iff.mpr taken,
      require_iff.mpr ⟨rfl,fetch_done.mpr ⟨failed,rfl⟩⟩⟩⟩

def Stopped (src : Snapshot) (v : Datum) :=
  TypedSameType.Independent src.record 3 ∧ TypedStorage.Allocated src.record.view.element 3 ∧
    ∃ log, Trace (interrupted src v) [] .typeError log ∧ Admits Update.word log

theorem stopped_iff : Stopped src v ↔ Draft.Interrupted src v := by
  constructor
  · rintro ⟨free,new,log,ran,adm⟩
    obtain ⟨write,missing,failed⟩ := interrupted_iff.mp ran
    exact ⟨free,TypedStorage.allocated_iff.mp new,.replacement rfl,
      ⟨log,first_iff.mp write,adm⟩,missing,failed⟩
  · rintro ⟨free,new,_,⟨log,write,adm⟩,missing,failed⟩
    exact ⟨free,TypedStorage.allocated_iff.mpr new,log,
      interrupted_iff.mpr ⟨first_iff.mpr write,missing,failed⟩,adm⟩

end JsProof.Test262.TypedWithResizeComposition
