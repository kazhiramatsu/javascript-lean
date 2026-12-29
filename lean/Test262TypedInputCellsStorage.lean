import Test262TypedInputCellsRealm
import Test262Reflexivity

/-!
The state carries a projection of a private backing store. Recover a
physical write history for both byte orders and all permitted NaN
payloads. Every index beyond the written prefix retains the zero bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)

def raised (test : Bool) (out : End State) : Bool :=
  if test then
    match out.heap.extra.error with
    | none => false
    | some i => decide (out.status = .throwValue (.object i) ∧ out.heap.node i = some errorObject)
  else decide (out.status = .typeError ∧ out.heap.extra.error = none)

def Raised (test : Bool) (out : End State) : Prop :=
  if test then
    ∃ id, out.heap.extra.error = some id ∧ out.status = .throwValue (.object id) ∧
      out.heap.node id = some errorObject
  else out.status = .typeError ∧ out.heap.extra.error = none

theorem caught {test : Bool} {out : End State} (ok : raised test out = true) : Raised test out := by
  cases test with
  | false =>
    rw [Raised,ite_eq_right (by decide)]
    exact of_decide_eq_true ok
  | true =>
    rw [raised,ite_eq_left rfl] at ok
    cases seen : out.heap.extra.error with
    | none => rw [seen] at ok;cases ok
    | some id =>
      rw [seen] at ok
      exact ⟨id,seen,of_decide_eq_true ok⟩

def results (e : Element) := if TypedArrayWrite.isBig e then Datum.big 0
  else match e with
    | .float16 | .float32 | .float64 => .number .nan
    | _ => .number .posZero

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1600000 in
theorem hole_or_zero (e : Element) :
    lane e (if TypedArrayWrite.isBig e then .big 0 else .undef) = some (results e) := by
  cases e <;> kernel_rfl

def writes (p : Program) : Column :=
  if p.big && !p.initialized then [] else List.replicate 2 (if p.big then .big 0 else .undef)

def expected (p : Program) (e : Element) : Column :=
  if p.big && !p.initialized then [] else List.replicate 2 (results e)

theorem normalized (p : Program) {e : Element} (tag : TypedArrayWrite.isBig e = p.big) :
    normalize e (writes p) = some (expected p e) := by
  rw [writes,expected]
  split
  · rfl
  · have one := hole_or_zero e
    rw [tag] at one
    exact TypedColumn.normalize_iff.mpr
      (.cons (TypedColumn.lane_iff.mp one) (.cons (TypedColumn.lane_iff.mp one) .nil))

def Stored (p : Place) (e : Element) (raw decoded : Column) :=
  ∀ le, ∃ log, Committed (p.view e) le p.count raw decoded [] log ∧
    DataViews.Admits DataViews.Update.word log ∧
    ∀ (pick : DataViews.Encoding) j, raw.length ≤ j →
      (TypedArrayIndex.Snapshot.mk (p.view e) le (DataViews.replay pick log)).value j =
        (TypedArrayIndex.Snapshot.mk (p.view e) le DataViews.zeros).value j

theorem stored {p : Place} {e : Element} {raw decoded : Column}
    (small : p.count ≤ 10) (room : raw.length ≤ p.count)
    (norm : normalize e raw = some decoded) : Stored p e raw decoded := by
  intro le
  obtain ⟨log,bytes⟩ := commit (start:=[]) small (p.size e) room norm le
    (by intro _ bad;cases bad)
  exact ⟨log,bytes,bytes.admits,bytes.unchanged⟩

theorem member {family : Family} (only : family ≠ .all) {e : Element} {half : Bool}
    (ok : e ∈ family.elements half) :
    TypedArrayWrite.isBig e = decide (family = .big) := by
  have valid := ((family.admitted e half).mp ok).1
  cases family with
  | all => exact False.elim (only rfl)
  | numeric | big => cases e <;> first | rfl | cases valid
end JsProof.Test262.TypedInputCells
