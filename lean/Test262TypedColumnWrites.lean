import Test262TypedColumnConvert

/-!
Record the whole dense write sequence. The same x-to-y lane is
observed for every permitted floating NaN encoding, including both
byte orders. No equality of byte sequences is inferred for NaNs.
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

def update (w : Witness) (le : Bool) (i n : Nat) (variableNaN : Bool) : Update :=
  ⟨region w le i,format w.view.element,n,variableNaN⟩

inductive Writes (w : Witness) (le : Bool) :
    Nat → Column → Column → History → History → Prop where
  | nil : Writes w le i [] [] before before
  | cons : TypedArrayWrite.scalar (TypedArrayWrite.isBig w.view.element) x = some (.normal d) →
      (format w.view.element).encode (converted w.view.element d) = some (n,flagged) →
      (format w.view.element).decode n = .primitive y →
      Writes w le (i+1) xs ys (update w le i n flagged :: before) after →
      Writes w le i (x::xs) (y::ys) before after

variable {w : Witness} {le : Bool} {i : Nat} {xs ys : Column} {start last : History}

theorem Normalized.written (ready : Normalized w.view.element xs ys) (le : Bool) (i : Nat)
    (start : History) : ∃ last, Writes w le i xs ys start last := by
  induction ready generalizing i start with
  | nil => exact ⟨_,.nil⟩
  | cons head _ ih =>
    cases head with
    | @primitive d n flagged conv enc dec =>
      obtain ⟨_,done⟩ := ih (i+1) (update w le i n flagged :: start)
      exact ⟨_,.cons conv enc dec done⟩

theorem Writes.normalized (done : Writes w le i xs ys start last) :
    Normalized w.view.element xs ys := by
  induction done with
  | nil => exact .nil
  | cons converted encoded read _ ih => exact .cons (.primitive converted encoded read) ih

theorem Writes.valid (done : Writes w le i xs ys start last)
    (prior : ∀ u ∈ start, u.Valid) : ∀ u ∈ last, u.Valid := by
  induction done with
  | nil => exact prior
  | cons _ encoded _ _ ih =>
    apply ih
    intro u found
    cases found with
    | tail _ seen => exact prior u seen
    | head =>
      have fits := DataViews.Format.encoded encoded
      have width := (TypedArrayResize.codec w.view.element).1
      refine ⟨width.symm,?_,fits.2⟩
      change _ < 256^w.view.element.bytes
      rw [← width]
      exact fits.1

theorem Writes.admits (done : Writes w le i xs ys [] last) :
    Admits Update.word last :=
  DataViews.canonical (done.valid fun _ h => by cases h)

theorem Writes.earlier (done : Writes w le i xs ys start last) (pick : Encoding)
    (j : Nat) (before : j < (region w le i).start) :
    replay pick last w.view.buffer j = replay pick start w.view.buffer j := by
  induction done with
  | nil => rfl
  | @cons x d n flag y i xs ys start last _ _ _ _ ih =>
    have below : j < (region w le (i+1)).start := by
      rw [← successive]
      exact Nat.lt_of_lt_of_le before (Nat.le_add_right _ _)
    exact (ih below).trans ((recorded pick start (update w le i n flag)).outside
      _ _ (.inr (.inl before)))

theorem Writes.extends (done : Writes w le i xs ys start last) {u : Update}
    (hit : u ∈ start) : u ∈ last := by
  induction done with
  | nil => exact hit
  | cons _ _ _ _ ih => exact ih (.tail _ hit)

theorem Writes.read (done : Writes w le i xs ys start last) {pick : Encoding}
    (admits : Admits pick last) {j : Nat} {v : Datum}
    (present : atIndex ys j = some v) :
    (Snapshot.mk w le (replay pick last)).value (i+j) = .primitive v := by
  induction done generalizing j with
  | nil => cases present
  | @cons x d n flag y i xs ys start last _ enc dec rest ih =>
    cases j with
    | zero =>
      cases present
      let u := update w le i n flag
      have kept : (region w le i).read (replay pick last) =
          (region w le i).read (replay pick (u::start)) := by
        apply DataViews.pack_congr
        intro m inside
        apply rest.earlier
        rw [← successive]
        exact Nat.add_lt_add_left inside _
      change (format w.view.element).decode ((region w le i).read (replay pick last)) = _
      rw [kept]
      change u.format.decode (u.span.read (replay pick (u::start))) = _
      rw [(recorded pick start u).recovered]
      obtain ⟨fixed,nan⟩ := admits u (rest.extends (.head _))
      cases flag with
      | false =>
        rw [fixed rfl]
        have bound : u.word < 256^u.span.width := by
          change n < 256^w.view.element.bytes
          rw [← (TypedArrayResize.codec w.view.element).1]
          exact (DataViews.Format.encoded enc).1
        rw [Nat.mod_eq_of_lt bound]
        exact dec
      | true => exact (nan rfl).trans (((DataViews.Format.encoded enc).2 rfl).symm.trans dec)
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih admits present
end JsProof.Test262.TypedColumn
