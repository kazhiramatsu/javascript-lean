import Test262IteratorBufferRead

/-!
Store each primitive using the selected fixed format and then read it
back from actual bytes. Every write can choose a distinct permitted
floating-point NaN representation. The two byte orders are arbitrary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
open TypedArrayResize (format codec)
open TypedArrayIndex (converted)
open DataViews (Format Stores Admits Update pack_congr canonical)

def cell (kind : Element) (x : Datum) : Option Datum := do
  let (word,_) ← (format kind).encode (converted kind x)
  let .primitive y := (format kind).decode word | none
  return y

def convert (kind : Element) : Column → Option Column
  | [] => some []
  | x::xs => do
    let y ← cell kind x
    return y :: (← convert kind xs)

theorem encoded {k x y} : cell k x = some y ↔
    ByteConversions.Encoded (format k) (converted k x) y := by
  constructor
  · intro ok
    obtain ⟨⟨word,nan⟩,yes,rest⟩ := unpack ok
    refine ⟨_,_,yes,?_⟩
    dsimp only at rest
    cases value : (format k).decode word <;> rw [value] at rest <;> cases rest
    rfl
  · rintro ⟨word,nan,yes,got⟩
    apply repack yes
    dsimp only
    rw [got]
    rfl

def Stored (a : Fixed) (little : Bool) (i : Nat) (x y : Datum) (h t : Bytes) : Prop :=
  ∃ word nan, (format a.kind).encode (converted a.kind x) = some (word,nan) ∧
    (format a.kind).decode word = .primitive y ∧
    let u : Update := ⟨a.span little i,format a.kind,word,nan⟩
    ∃ pick, Admits pick [u] ∧ Stores u.span (pick u) h t

inductive Writes (a : Fixed) (little : Bool) :
    Nat → Column → Column → Bytes → Bytes → Prop where
  | endOfList : Writes a little a.count [] [] h h
  | cons : i < a.count → Stored a little i x y h t →
      Writes a little (i+1) xs ys t z → Writes a little i (x::xs) (y::ys) h z

variable {a : Fixed} {little : Bool} {i j : Nat} {x y : Datum} {xs ys : Column} {h t z : Bytes}

theorem fits (a : Fixed) (little : Bool) (i : Nat)
    {word nan} (hit : (format a.kind).encode x' = some (word,nan)) :
    (Update.mk (a.span little i) (format a.kind) word nan).Valid := by
  have width : (a.span little i).width = (format a.kind).width := (codec _).1.symm
  refine ⟨width,?_,(Format.encoded hit).2⟩
  change word < 256^(a.span little i).width
  rw [width]
  exact (Format.encoded hit).1

theorem write (ok : convert a.kind xs = some ys) (len : i + xs.length = a.count)
    (little : Bool) (h : Bytes) : ∃ t, Writes a little i xs ys h t := by
  induction xs generalizing i ys h with
  | nil =>
    cases ok
    rw [List.length_nil,Nat.add_zero] at len
    cases len
    exact ⟨_,.endOfList⟩
  | cons x xs ih =>
    obtain ⟨y,one,rest⟩ := unpack ok
    obtain ⟨rows,more,eq⟩ := unpack rest
    cases eq
    obtain ⟨w,nan,yes,read⟩ := encoded.mp one
    let u : Update := ⟨a.span little i,format a.kind,w,nan⟩
    have valid : u.Valid := fits a little i yes
    rw [List.length_cons,← Nat.succ_add_eq_add_succ] at len
    obtain ⟨t,done⟩ := ih more len (u.span.write w h)
    refine ⟨_,.cons (len ▸ Nat.le_add_right (i+1) xs.length)
      ⟨_,_,yes,read,Update.word,canonical ?_,u.span.stores w h⟩ done⟩
    intro other mem
    cases mem with
    | head => exact valid
    | tail _ e => cases e

theorem Stored.outside (ok : Stored a little i x y h t)
    (before : j < i * a.kind.bytes) : t a.buffer j = h a.buffer j := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ok
  exact w.outside _ _ (.inr (.inl before))

theorem Stored.read (ok : Stored a little i x y h t) :
    (format a.kind).decode ((a.span little i).read t) = .primitive y := by
  obtain ⟨word,nan,yes,read,pick,agree,w⟩ := ok
  let u : Update := ⟨a.span little i,format a.kind,word,nan⟩
  have keep := agree u (.head _)
  have recovered : (a.span little i).read t = pick u % 256^(a.span little i).width := w.recovered
  rw [recovered]
  cases flag : nan with
  | false =>
    have same : pick u = word := keep.1 flag
    rw [same,Nat.mod_eq_of_lt (fits a little i yes).2.1,read]
  | true =>
    exact (keep.2 flag).trans (((Format.encoded yes).2 flag).symm.trans read)

theorem Writes.earlier (done : Writes a little i xs ys h z)
    (before : j < i * a.kind.bytes) : z a.buffer j = h a.buffer j := by
  induction done with
  | endOfList => rfl
  | @cons i _ _ _ _ _ _ _ _ stored _ ih =>
    have later : j < (i+1) * a.kind.bytes := by
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le before (Nat.le_add_right ..)
    exact (ih later).trans (stored.outside before)

theorem Writes.read (done : Writes a little i xs ys h z)
    (hit : atIndex ys j = some y) :
    (format a.kind).decode ((a.span little (i+j)).read z) = .primitive y := by
  induction done generalizing j with
  | endOfList => cases hit
  | @cons i x y' h t xs ys z _ stored rest ih =>
    cases j with
    | zero =>
      cases hit
      have same : (a.span little i).read z = (a.span little i).read t := by
        apply pack_congr
        intro m inside
        apply rest.earlier
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left inside _
      rw [Nat.add_zero,same,stored.read]
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih hit
end JsProof.Test262.IteratorBuffer
