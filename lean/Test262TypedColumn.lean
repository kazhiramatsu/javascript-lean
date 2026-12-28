import Test262TypedColumnWrites

/-!
Construct an unshared dense typed view from primitive data with no
assumption of lossless conversion. Both helper and direct calls
preserve the source length. No NaN payload is fixed by the source.
The read theorem applies to every permitted payload sequence.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedColumn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedCtorNew (Source)
open TypedArrayIndex (region converted successive)
open DataViews (Update History Encoding Admits replay recorded)
open TypedArrayResize (format)

open TypedCtorNew (options options_match)
open TypedArrayIndex (chosen)

def input (via : Bool) (xs : Column) : Source := .list via xs

def ready (via : Bool) (xs : Column) (e : Element) :=
  ((input via xs).sample e).request.ok e && (input via xs).input e

def witness (via : Bool) (xs : Column) (e : Element) (f : Factory) :=
  ((input via xs).sample e).record e f

def image (via : Bool) (xs : Column) (e : Element) (f : Factory) (le : Bool)
    (pick : Encoding) (log : History) : Snapshot :=
  ⟨witness via xs e f,le,replay pick log⟩

structure Built (via : Bool) (xs ys : Column) (e : Element)
    (f : Factory) (le : Bool) (log : History) : Prop where
  source : (input via xs).allocation e
  allocated : TypedArraySetup.Built ((input via xs).sample e).request e f
  size : (witness via xs e f).length = some xs.length
  writes : Writes (witness via xs e f) le 0 xs ys [] log

variable {via : Bool} {xs ys : Column} {e : Element} {f : Factory} {le : Bool}
    {log : History} {flags : Features}

theorem built (ok : ready via xs e = true) (decoded : normalize e xs = some ys)
    (off : via = true → flags.immutable = false)
    (selected : f ∈ options via flags) (le : Bool) :
    ∃ log, Built via xs ys e f le log := by
  have matched : f ∈ ((input via xs).sample e).options flags := by
    rw [options_match (input via xs) e flags off]
    exact selected
  obtain ⟨request,legal⟩ := Bool.and_eq_true_iff.mp ok
  have converted : Normalized (witness via xs e f).view.element xs ys :=
    normalize_iff.mp decoded
  obtain ⟨log,recorded⟩ := converted.written le 0 []
  exact ⟨log,Source.allocated legal,TypedArraySetup.built request (chosen matched),
    TypedArrayIndex.length request f,recorded⟩

theorem Built.normalized (done : Built via xs ys e f le log) : Normalized e xs ys :=
  done.writes.normalized

theorem Built.sizeOf (done : Built via xs ys e f le log) (pick : Encoding) :
    (image via xs e f le pick log).record.length = some ys.length := by
  rw [done.normalized.length]
  exact done.size

theorem Built.admits (done : Built via xs ys e f le log) : Admits Update.word log :=
  done.writes.admits

theorem Built.read (done : Built via xs ys e f le log) {pick : Encoding}
    (allowed : Admits pick log) {i : Nat} {y : Datum} (atI : atIndex ys i = some y) :
    (image via xs e f le pick log).value i = .primitive y := by
  have h := done.writes.read allowed atI
  rw [Nat.zero_add] at h
  exact h

theorem Built.invariant (done : Built via xs ys e f le log) {a b : Encoding}
    (first : Admits a log) (second : Admits b log) {i : Nat} (valid : i < xs.length) :
    (image via xs e f le a log).value i = (image via xs e f le b log).value i := by
  rw [← done.normalized.length] at valid
  obtain ⟨_,hit⟩ := TypedArrayIndex.in_range.mpr valid
  exact (done.read first hit).trans (done.read second hit).symm
end JsProof.Test262.TypedColumn
