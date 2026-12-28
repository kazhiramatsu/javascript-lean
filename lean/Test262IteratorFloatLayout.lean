import Test262IteratorSearch
import Test262TypedArrayWriteElement

/-!
A length-tracking, zero-offset floating-point view of an unshared buffer.
No resize can interleave with the direct primitive stores. A fresh
witness checks the index even though its extent remains constant.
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
open KeyedTable.Read (take word datum Reader number)
open Assign (lengthKey indexKey)

def floating : List Element := [.float16,.float32,.float64]

def constructors (enabled : Bool) : List Element :=
  [.float32,.float64,.float32] ++ (if enabled then [.float16] else [])

theorem member {e : Element} {enabled : Bool} (hit : e ∈ constructors enabled) :
    e ∈ floating := by
  cases enabled <;> cases e <;> first | exact (by decide) | (revert hit; decide)

def layout (e : Element) (le : Bool) : Layout := ⟨owner,⟨e,0,0,none⟩,le⟩
def room (n : Nat) (e : Element) (h : Bytes) : TypedArrayWrite.State Unit :=
  ⟨.live (n*e.bytes),h,⟨[],()⟩⟩

def state (n : Nat) (e : Element) (le : Bool) (h : Bytes) :=
  (layout e le).snapshot (room n e h)

def span (e : Element) (le : Bool) (i : Nat) : Span := ⟨0,i*e.bytes,e.bytes,le⟩

def item (v : Number) : V := .primitive (.number v)
def inert : TypedArrayWrite.Primitive Unit := fun _ _ => none

def Cast (n : Nat) (e : Element) (le : Bool) (h : Bytes) (x : Number) :=
  TypedArrayWrite.Converted inert (layout e le) (room n e h) (item x)
    (.normal (.number x),room n e h)

def Assignment (n : Nat) (e : Element) (le : Bool) (h : Bytes) (i : Nat) (x : Number) (k : Bytes) :=
  ElementWrite inert (layout e le) (room n e h) (.ofNat i) (item x) (.normal true,room n e k)

variable {e : Element} {le : Bool} {n i j : Nat} {h : Bytes} {x : Number}

theorem cases_float (u : e ∈ floating) : e = .float16 ∨ e = .float32 ∨ e = .float64 := by
  rw [floating,List.mem_cons,List.mem_cons,List.mem_singleton] at u
  exact u

theorem cast (u : e ∈ floating) (n : Nat) (le : Bool) (h : Bytes) (x : Number) :
    Cast n e le h x := by
  rcases cases_float u with rfl|rfl|rfl <;> exact .scalar rfl rfl

theorem encode (u : e ∈ floating) (le : Bool) (x : Number) :
    TypedArrayWrite.encode (layout e le) (.number x) = (format e).encode (item x) := by
  rcases cases_float u with rfl|rfl|rfl <;> rfl

theorem length (n : Nat) (e : Element) (le : Bool) (h : Bytes) :
    (state n e le h).record.length = some n := by
  have length := TypedArrays.tracking_length (i:=owner) (v:=(layout e le).view)
    (n:=n*e.bytes) rfl (Nat.zero_le _)
  change _ = some ((n*e.bytes-0) / e.bytes) at length
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive] at length
  exact length

theorem span_eq (n : Nat) (e : Element) (le : Bool) (h : Bytes) (i : Nat) :
    (state n e le h).span i = span e le i := by
  change (⟨0,0+i*e.bytes,e.bytes,le⟩ : Span) = _
  rw [Nat.zero_add];rfl

set_option exponentiation.threshold 4096 in
theorem exact_index (small : i ≤ 2^53) :
    NumberOps.Exact (.number (.ofNat i)) (.ofNat i) ∧ Number.ofNat i ≠ .negZero := by
  have yes := Number.natural_exact small
  constructor
  · rw [NumberOps.Exact,NumberOps.numerator,yes]
    rfl
  · intro neg
    rw [neg] at yes
    cases yes

theorem valid (small : i ≤ 2^53) :
    TypedArrayIndex.Valid (state n e le h).record (.ofNat i) j ↔ i = j ∧ i < n := by
  obtain ⟨exactN,sign⟩ := exact_index small
  constructor
  · intro ok
    obtain ⟨size,sz,lt⟩ := ok.bound
    rw [length] at sz
    cases sz
    have eq : (Int.ofNat i) = (Int.ofNat j) := Option.some.inj
      ((ByteConversions.integer_iff.mpr exactN).symm.trans (ByteConversions.integer_iff.mpr ok.exact))
    cases eq
    exact ⟨rfl,lt⟩
  · rintro ⟨rfl,inside⟩
    exact ⟨exactN,sign,_,length ..,inside⟩

theorem outside (u : e ∈ floating) (small : i ≤ 2^53) (gone : n ≤ i) :
    Assignment n e le h i x h := by
  refine TypedArrayWrite.after_conversion (cast u n le h x) ?_
  intro j found
  exact Nat.not_lt_of_ge gone ((valid (n:=n) (le:=le) (h:=h) (e:=e) small).mp found).2
end JsProof.Test262.IteratorFloat
