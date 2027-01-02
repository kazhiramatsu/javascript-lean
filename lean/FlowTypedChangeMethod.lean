import FlowTypedSetStoreHistory
import FlowTypedChangeGather
import FlowTypedWithArguments

/-! Join the selected method to the fresh destination's byte history.
Sorting admits stable order independent of callback scheduling, with
the original bound on descending comparison arithmetic. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeComposition
open TypedChange
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open TypedArrayStates (Layout target)
open Objects.TypedArrays (Element Witness)
open ByteConversions (Column)
open Values (Datum)
open Flow.Linear (Code effect ask ask_iff)
open DataViewFlow (Trace)
variable {r : TypedChange.Row} {op : TypedChange.Action} {a : Snapshot}
  {n i : Nat} {l : Layout} {w : Witness} {e : Element} {f : Factory} {le : Bool}
  {xs ys : Column} {h t : Objects.DataViews.History}
open TypedSpeciesDefault (fresh)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (followed)
open TypedWithComposition (dispatch dispatches copy copy_iff)
open TypedRangeComposition (port models callable)
open Flow.TypedRanges (replacement replacement_iff)
variable {desc : Bool} {x y : Datum}

def sort (a : Snapshot) (desc : Bool) (xs : Column) :=
  (assertResult (collect a 0 xs.length) xs).bind fun _ =>
    Flow.SortSchedule.arrange (actionKey desc) (xs.map Objects.Value.primitive)

theorem sort_iff : Trace (sort a desc xs) () (ys.map Objects.Value.primitive) () ↔
    Gathered a 0 xs ∧ Objects.TypedArrays.Order.InOrder (actionKey desc) xs ys := by
  rw [sort,followed,assert_iff,collect_iff]
  exact and_congr Iff.rfl ordered_iff

def replace (n : Nat) (i v : Datum) :=
  replacement (port (fun _ => some n) (dispatch .plain) callable false)
    (.primitive i) (.primitive v)

theorem replace_iff {q : Flow.TypedRanges.Decision} :
    Trace (replace n x y) TypedWith.start (.normal q) TypedWith.start ↔
      Objects.TypedArrays.Replacement.Checked (TypedWith.machine .plain (some n))
        TypedWith.start (.primitive x) (.primitive y) (.normal q,TypedWith.start) :=
  replacement_iff (models (dispatches .plain) (fun _ => some n) callable false)

def Body (r : TypedChange.Row) (a : Snapshot) (log : Objects.DataViews.History) :=
  let xs := r.origin.cells
  let dst := fresh a.record.view.element xs.length
  match r.op with
  | .reverse => Trace (reverse a dst 0 xs.length) [] r.expected log
  | .sort desc => Trace (sort a desc xs) () (r.expected.map Objects.Value.primitive) () ∧ Difference desc
  | .replace i x => ∃ k v,
    Trace (replace xs.length i x) TypedWith.start (.normal (.copy xs.length k v)) TypedWith.start ∧
    Trace (copy a dst a.little k v 0 xs.length) [] r.expected log

theorem body_iff : Body r a h ↔ Method r a h := by
  unfold Body Method
  cases r.op with
  | reverse => exact reverse_iff
  | sort desc => exact (and_congr sort_iff Iff.rfl).trans and_assoc
  | replace i x => exact exists_congr fun _ => exists_congr fun _ => and_congr replace_iff copy_iff

def Finished (r : TypedChange.Row) (a : Snapshot) :=
  TypedSameType.Independent a.record r.origin.cells.length ∧
    ∃ log, TypedStorage.Copied a.record.view.element r.origin.cells.length a.little
      r.expected r.expected log ∧ Body r a log

theorem finished_iff : Finished r a ↔ Answer r a := by
  constructor
  · rintro ⟨distinct,log,storage,body⟩
    exact ⟨distinct,log,TypedStorage.copied_iff.mp storage,body_iff.mp body⟩
  · rintro ⟨distinct,log,storage,body⟩
    exact ⟨distinct,log,TypedStorage.copied_iff.mpr storage,body_iff.mpr body⟩

end JsProof.Test262.TypedChangeComposition
