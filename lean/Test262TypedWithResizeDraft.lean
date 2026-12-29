import Test262TypedWithResizeMachine

/-!
Live draft §%TypedArray%.prototype.with, step ? TypedArraySetElement.
A failed write after a successful replacement. This profile is separate
from the 2025 text, which marks Set with ! on this path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

open TypedWith (Take fetches)
open TypedSpeciesDefault (fresh)

namespace Draft

theorem unique {a : Snapshot} {i k : Nat} {v x y : Datum}
    (one : Take a k v i x) (two : Take a k v i y) : x = y := by
  cases one with
  | replacement same =>
    cases two with
    | replacement => rfl
    | original diff => exact False.elim (diff same)
  | original diff read =>
    cases two with
    | replacement same => exact False.elim (diff same)
    | original _ other =>
      let h : Heap Unit := ⟨[],()⟩
      let calls : Calls Unit := fun _ _ _ t => (.typeError,t)
      cases (read Unit calls h 0).symm.trans (other Unit calls h 0)
      rfl

variable {e : Element} {a : Snapshot} {v : Datum} {xs : Column}

structure Interrupted (a : Snapshot) (v : Datum) : Prop where
  independent : TypedSameType.Independent a.record 3
  allocated : TypedSameType.Allocated a.record.view.element 3
  replacement : Take a 0 v 0 v
  written : ∃ log, Writes (fresh a.record.view.element 3) a.little 0 [v] [v] [] log ∧
    Admits Update.word log
  missing : Take a 0 v 1 .undef
  failed : TypedArrayWrite.scalar (TypedArrayWrite.isBig a.record.view.element) .undef = some .typeError

theorem interrupted (view : Image a xs) (count : xs.length = 1)
    (independent : TypedSameType.Independent a.record 3)
    (kind : TypedArrayWrite.isBig a.record.view.element = true)
    (encoded : TypedColumn.lane a.record.view.element v = some v) : Interrupted a v := by
  have converted : Normalized (fresh a.record.view.element 3).view.element [v] [v] :=
    .cons (TypedColumn.lane_iff.mp encoded) .nil
  obtain ⟨log,write⟩ := converted.written (w:=fresh a.record.view.element 3) a.little 0 []
  refine ⟨independent,TypedSameType.allocated _ _,.replacement rfl,⟨log,write,write.admits⟩,
    .original (by decide) ?_,?_⟩
  · have miss : atIndex xs 1 = none := by
      cases eq : atIndex xs 1 with
      | none => rfl
      | some x =>
        have hit := TypedArrayIndex.in_range.mp ⟨x,eq⟩
        rw [count] at hit
        exact False.elim (Nat.lt_irrefl _ hit)
    have got := view.read (i:=1) (by decide)
    rw [TypedWith.item,miss] at got
    exact got
  · rw [kind];rfl

theorem Interrupted.excludes (bad : Interrupted a v) :
    ¬ Copied a 3 0 v xs := by
  intro completed
  obtain ⟨_,_,_,steps⟩ := completed.byteResult
  cases steps with
  | next _ _ tail =>
    cases tail with
    | next choice write _ =>
      cases unique bad.missing choice
      cases write with
      | cons converted _ _ _ =>
        have fail : TypedArrayWrite.scalar
            (TypedArrayWrite.isBig (fresh a.record.view.element 3).view.element) .undef = some .typeError :=
          bad.failed
        rw [fail] at converted
        cases converted

end Draft
end JsProof.Test262.TypedWithResize
