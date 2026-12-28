import Test262IteratorFloatLayout

/-!
ECMA-262 §§10.4.5.18 and 25.1.3.17. Use the standard ElementWrite
model as a canonical execution and also admit every choice of NaN
encoding accepted by the projected codec. Distinct spans stay disjoint.
An out-of-bounds direct assignment succeeds and writes no bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness Fixed)
open DataViews (Bytes zeros Span Stores Update Encoding Admits)
open TypedArrayResize (format)
open TypedArrayWrite (Layout ElementWrite)
open IteratorResize (owner)
open ArraySearch (Method Query Request Trail Visits Searches)
open KeyedTable.Read (take datum Reader number)
open Assign (lengthKey indexKey)

structure Entry where
  index : Nat
  value : Number
  deriving Repr, Lean.ToExpr

def Entry.exact (x : Entry) (e : Element) :=
  ByteConversions.compare (format e) (item x.value) (.number x.value)

def Entry.allowed (x : Entry) :=
  decide (x.index ≤ 2^53) && floating.all x.exact

def update (e : Element) (le : Bool) (i word : Nat) (nan : Bool) : Update :=
  ⟨span e le i,format e,word,nan⟩

inductive Applied (n : Nat) (e : Element) (le : Bool) (h : Bytes) (x : Entry) :
    Bytes → Prop where
  | missed : n ≤ x.index → Assignment n e le h x.index x.value h → Applied n e le h x h
  | stored : Cast n e le h x.value →
      TypedArrayIndex.Valid (state n e le h).record (.ofNat x.index) x.index →
      (format e).encode (item x.value) = some (word,nan) →
      (format e).decode word = item x.value →
      Admits pick [update e le x.index word nan] →
      Stores (span e le x.index) (pick (update e le x.index word nan)) h k →
      Applied n e le h x k

variable {n i j word : Nat} {e : Element} {le nan : Bool} {h k : Bytes} {x : Entry}
  {pick : Encoding} {value : Number} {v : Number}

theorem permitted (encoded : (format e).encode (item v) = some (word,nan)) :
    Admits Update.word [update e le i word nan] := by
  apply DataViews.canonical
  intro u member
  cases member with
  | head =>
    have ok := DataViews.Format.encoded encoded
    rw [(TypedArrayResize.codec e).1] at ok
    exact ⟨(TypedArrayResize.codec e).1.symm,ok⟩
  | tail _ rest => cases rest

theorem assignment (u : e ∈ floating) (small : i ≤ 2^53) (inside : i < n)
    (encoded : (format e).encode (item value) = some (word,nan)) :
    Assignment n e le h i value ((span e le i).write word h) := by
  have pos := (valid (e:=e) (n:=n) (le:=le) (h:=h) small).mpr ⟨rfl,inside⟩
  have convert : TypedArrayWrite.encode (layout e le) (.number value) = some (word,nan) :=
    (encode u le _).trans encoded
  have eq : TypedArrayWrite.write (layout e le) (room n e h) i word =
      room n e ((span e le i).write word h) := by
    rw [TypedArrayWrite.write]
    rw [show ((layout e le).snapshot (room n e h)).span i = span e le i from span_eq ..]
    rfl
  rw [Assignment,← eq]
  exact .done (cast u n le h _) (.hit pos convert)

theorem apply_cell (u : e ∈ floating) (ok : x.allowed = true) (n : Nat) (le : Bool) (h : Bytes) :
    ∃ k, Applied n e le h x k ∧ Assignment n e le h x.index x.value k := by
  rw [Entry.allowed,Bool.and_eq_true,decide_eq_true_iff,Values.checked_all] at ok
  by_cases inside : x.index < n
  · obtain ⟨word,nan,encoded,decoded⟩ := ByteConversions.compare_iff.mp (ok.2 e u)
    have admissible := permitted (i:=x.index) (le:=le) encoded
    exact ⟨_,.stored (cast u n le h _) ((valid ok.1).mpr ⟨rfl,inside⟩) encoded decoded
      admissible ((span e le x.index).stores word h),assignment u ok.1 inside encoded⟩
  · have gone := Nat.le_of_not_lt inside
    exact ⟨h,.missed gone (outside u ok.1 gone),outside u ok.1 gone⟩

theorem applies_outside (step : Applied n e le h x k) (gone : n ≤ x.index) : k = h := by
  cases step with
  | missed => rfl
  | stored _ valid =>
    obtain ⟨_,size,inside⟩ := valid.bound
    rw [length] at size
    cases size
    exact (Nat.not_lt_of_ge gone inside).elim

theorem selected (enc : (format e).encode (item v) = some (word,nan))
    (dec : (format e).decode word = item v)
    (ok : Admits pick [update e le i word nan])
    (store : Stores (span e le i) (pick (update e le i word nan)) h k) :
    (format e).decode ((span e le i).read k) = item v := by
  rw [store.recovered]
  have permitted := ok _ (.head _)
  have valid := DataViews.Format.encoded enc
  rw [(TypedArrayResize.codec e).1] at valid
  cases nan with
  | false =>
    rw [permitted.1 rfl]
    change (format e).decode (word % 256^e.bytes) = _
    rw [Nat.mod_eq_of_lt valid.1,dec]
  | true => exact (permitted.2 rfl).trans ((valid.2 rfl).symm.trans dec)
end JsProof.Test262.IteratorFloat
