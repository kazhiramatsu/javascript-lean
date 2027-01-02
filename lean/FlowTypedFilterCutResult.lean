import FlowTypedFilterCutLoop
import FlowLinearFetch

/-! On the abrupt BigInt path one write has already completed before
conversion of the next retained value fails. The same log cannot
contain a subsequent write. Normal copies retain every permitted log. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCutComposition
open TypedFilterCut
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect require)
open DataViewFlow (Trace)
variable {c : TypedFilterCut.Case} {a b : Snapshot} {e : Element} {le : Bool}
  {f : Factory} {fixed : Bool} {mem : Bytes} {area : TypedFilterCut.Area}
  {p : TypedFilterCut.Program}
open Values (Datum)
open Objects.DataViews (Admits Update)
open TypedSpeciesDefault (fresh)
open TypedColumnPlans (writes writes_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedTransformComposition (produce produce_iff)
open TypedTransform.Projection (before after)
open Flow.Linear (fetch fetch_done)
variable {log : Objects.DataViews.History}

def firstTwo (e : Element) (le : Bool) : Code Objects.DataViews.History (Objects.Completion Datum) :=
  (assertResult (writes (fresh e 3) le 0 [.big 1]) [.big 1]).bind fun _ =>
    fetch (TypedArrayWrite.scalar (TypedArrayWrite.isBig e) .undef) .done

theorem firstTwo_iff :
    Trace (firstTwo e le) [] .typeError log ↔
    TypedColumn.Writes (fresh e 3) le 0 [.big 1] [.big 1] [] log ∧
    TypedArrayWrite.scalar (TypedArrayWrite.isBig e) .undef = some .typeError := by
  rw [firstTwo,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,history,stored,cut⟩
    obtain ⟨failed,rfl⟩ := fetch_done.mp cut
    exact ⟨writes_iff.mp (assert_iff.mp (Flow.VM.execution_iff.mpr stored)),failed⟩
  · rintro ⟨prefixOk,failed⟩
    exact ⟨(),log,Flow.VM.execution_iff.mp (assert_iff.mpr (writes_iff.mpr prefixOk)),
      fetch_done.mpr ⟨failed,rfl⟩⟩

def Stopped (e : Element) (le : Bool) :=
  (∃ log, Trace (firstTwo e le) [] .typeError log ∧ Admits Update.word log) ∧
    ∀ ys log, ¬Trace (writes (fresh e 3) le 0 [.big 1,.undef,.undef]) [] ys log

theorem stopped_iff : Stopped e le ↔ Abrupt e le := by
  constructor
  · rintro ⟨⟨log,cut,adm⟩,noFull⟩
    obtain ⟨w,failed⟩ := firstTwo_iff.mp cut
    exact ⟨⟨log,w,adm⟩,failed,fun ys out h => noFull ys out (writes_iff.mpr h)⟩
  · rintro ⟨⟨log,w,adm⟩,failed,noFull⟩
    exact ⟨⟨log,firstTwo_iff.mpr ⟨w,failed⟩,adm⟩,fun ys out h => noFull ys out (writes_iff.mp h)⟩

def Transfer (e : Element) (le : Bool) (c : TypedFilterCut.Case) :=
  match c.expected e with
  | some ys => ∃ log, TypedStorage.Copied e c.kept.length le c.kept ys log
  | none => c.kept = [Datum.big 1,.undef,.undef] ∧ Stopped e le

theorem transfer_iff : Transfer e le c ↔ transferred e le c := by
  unfold Transfer transferred
  cases c.expected e with
  | some _ => exact exists_congr fun _ => TypedStorage.copied_iff
  | none => exact and_congr Iff.rfl stopped_iff

def FinishedRun (c : TypedFilterCut.Case) (a b : Snapshot) :=
  Scan c a b ∧ TypedSameType.Independent b.record c.kept.length ∧
  Trace (produce b.record c.last.heap.extra.kept.length) (before false) () (after false) ∧
  Transfer b.record.view.element a.little c

theorem finished_iff : FinishedRun c a b ↔ Finished c a b := by
  rw [FinishedRun,scan_iff,produce_iff,transfer_iff]
  exact ⟨fun ⟨run,dst,chosen,copied⟩ => ⟨run,dst,chosen,copied⟩,
    fun old => ⟨old.scanned,old.fresh,old.chosen,old.filled⟩⟩

end JsProof.Test262.TypedFilterCutComposition
