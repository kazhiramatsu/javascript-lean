import Test262TypedFilterCutLoop

/-!
Species allocation occurs after the entire captured traversal. Kept undefined is converted to NaN or an integer zero for numeric arrays. For BigInt it raises TypeError after the first destination write under the draft algorithm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open TypedWith (Image fetches)
open TypedSpecies (resultId)
open TypedTransform.Projection (Creates creates)

open DataViews (Admits Update)

def floating : Element → Bool
  | .float16 | .float32 | .float64 => true
  | _ => false

theorem classifier {e : Element} {half : Bool} (hit : e ∈ Family.numeric.elements half) :
    floating e = true ↔ e ∈ TypedArrayFamily.floats half := by
  cases half with
  | true => cases e <;> decide
  | false =>
    have away := ((Family.numeric.admitted _ _).mp hit).2
    cases e <;> first | decide | exact False.elim (away.elim Bool.false_ne_true (fun h => h rfl))

def Case.expected (e : Element) : Case → Option Column
  | .number => some [.number .posZero,.number (if floating e then .nan else .posZero)]
  | .first => some [.big 0]
  | _ => none

def Case.outcome (e : Element) (c : Case) :=
  match c.expected e with
  | some ys => decide (c.kept.length ≤ 10 ∧ normalize e c.kept = some ys)
  | none => decide (c.kept = [Datum.big 1,Datum.undef,Datum.undef] ∧
      TypedArrayWrite.isBig e = true ∧ TypedColumn.lane e (.big 1) = some (Datum.big 1))

structure Abrupt (e : Element) (le : Bool) : Prop where
  first : ∃ log, Writes (fresh e 3) le 0 [.big 1] [.big 1] [] log ∧ Admits Update.word log
  failure : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) .undef = some .typeError
  excluded : ∀ ys log, ¬Writes (fresh e 3) le 0 [Datum.big 1,Datum.undef,Datum.undef] ys [] log

theorem interrupted {e : Element} (le : Bool) (big : TypedArrayWrite.isBig e = true)
    (legal : TypedColumn.lane e (.big 1) = some (Datum.big 1)) : Abrupt e le := by
  have one : TypedColumn.Normalized (fresh e 3).view.element [.big 1] [.big 1] :=
    .cons (TypedColumn.lane_iff.mp legal) .nil
  obtain ⟨log,write⟩ := one.written (w:=fresh e 3) le 0 []
  have fail : TypedArrayWrite.scalar (TypedArrayWrite.isBig e) .undef = some .typeError := by
    rw [big];rfl
  refine ⟨⟨log,write,write.admits⟩,fail,?_⟩
  intro ys last total
  cases total with
  | cons _ _ _ tail =>
    cases tail with
    | cons convert _ _ _ => cases fail.symm.trans convert

def transferred (e : Element) (le : Bool) (c : Case) :=
  match c.expected e with
  | some ys => ∃ log, Stored e c.kept.length le c.kept ys log
  | none => c.kept = [Datum.big 1,Datum.undef,Datum.undef] ∧ Abrupt e le

structure Finished (c : Case) (a b : Snapshot) : Prop where
  scanned : Checked c a b
  fresh : Independent b.record c.kept.length
  chosen : Creates b.record false c.last.heap.extra.kept.length
  filled : transferred b.record.view.element a.little c

theorem finished {c : Case} {a b : Snapshot} (ok : Checked c a b)
    (fresh : Independent b.record c.kept.length)
    (parsed : c.outcome b.record.view.element = true) : Finished c a b := by
  refine ⟨ok,fresh,creates ..,?_⟩
  unfold transferred
  unfold Case.outcome at parsed
  cases h : c.expected b.record.view.element with
  | none =>
    rw [h] at parsed
    obtain ⟨shape,big,first⟩ := of_decide_eq_true parsed
    exact ⟨shape,interrupted _ big first⟩
  | some ys =>
    rw [h] at parsed
    obtain ⟨small,exactly⟩ := of_decide_eq_true parsed
    exact TypedSameType.completed small rfl exactly _
end JsProof.Test262.TypedFilterCut
