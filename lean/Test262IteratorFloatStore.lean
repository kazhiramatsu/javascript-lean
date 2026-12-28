import Test262IteratorFloatWrite

/-!
Refinement of source-order assignments to unshared bytes, for any
allowed NaN payload at each individual store. The canonical execution
is included. A write at another index never disturbs the current span.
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

abbrev Contents := Nat → Number
def blank : Contents := fun _ => .posZero

def assign (a : Contents) (n : Nat) (x : Entry) : Contents :=
  if x.index < n then fun i => if i = x.index then x.value else a i else a

def fill (n : Nat) : Contents → List Entry → Contents
  | a,[] => a
  | a,x::xs => fill n (assign a n x) xs

def Image (n : Nat) (e : Element) (le : Bool) (a : Contents) (h : Bytes) :=
  ∀ j, j < n → (format e).decode ((span e le j).read h) = item (a j)

inductive Effects (n : Nat) (e : Element) (le : Bool) : Bytes → List Entry → Bytes → Prop where
  | done : Effects n e le h [] h
  | write : Applied n e le h x t → Effects n e le t xs k → Effects n e le h (x::xs) k

inductive Standard (n : Nat) (e : Element) (le : Bool) : Bytes → List Entry → Bytes → Prop where
  | done : Standard n e le h [] h
  | write {x : Entry} : Assignment n e le h x.index x.value t → Standard n e le t xs k →
      Standard n e le h (x::xs) k

variable {n j : Nat} {e : Element} {le : Bool} {h k : Bytes} {x : Entry} {xs : List Entry}
    {a : Contents}

theorem fresh (u : e ∈ floating) (n : Nat) (le : Bool) : Image n e le blank zeros := by
  intro j _
  rw [Span.read,DataViews.pack_zero (bytes:=zeros) (fun _ => rfl)]
  rcases cases_float u with rfl|rfl|rfl <;> rfl

theorem write_ok (image : Image n e le a h) (step : Applied n e le h x k) :
    Image n e le (assign a n x) k := by
  intro j inside
  cases step with
  | missed bad =>
    rw [assign,ite_eq_right (Nat.not_lt_of_ge bad)]
    exact image j inside
  | stored _ valid enc dec ok stored =>
    obtain ⟨_,size,live⟩ := valid.bound
    rw [length] at size
    cases size
    rw [assign,ite_eq_left live]
    by_cases eq : j = x.index
    · subst j
      rw [ite_eq_left rfl]
      exact selected enc dec ok stored
    · have apart : (span e le x.index).Apart (span e le j) :=
        ForOf.Typed.apart (IteratorResize.span e n) le (Ne.symm eq)
      rw [ite_eq_right eq,stored.framed apart]
      exact image j inside

theorem Effects.image (steps : Effects n e le h xs k) (before : Image n e le a h) :
    Image n e le (fill n a xs) k := by
  induction steps generalizing a with
  | done => exact before
  | write put _ ih => exact ih (write_ok before put)

theorem available (u : e ∈ floating) (ok : xs.all Entry.allowed = true)
    (n : Nat) (le : Bool) (h : Bytes) :
    ∃ k, Effects n e le h xs k ∧ Standard n e le h xs k := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done,.done⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨t,first,canonical⟩ := apply_cell u ok.1 n le h
    obtain ⟨k,rest,used⟩ := ih ok.2 t
    exact ⟨k,.write first rest,.write canonical used⟩

theorem concrete (image : Image n e le a h) (inside : j < n) :
    (state n e le h).value j = item (a j) := by
  rw [TypedArrayIndex.Snapshot.value,span_eq]
  exact image j inside

theorem independent (u : e ∈ floating) (left : Effects n e le zeros xs h)
    (right : Effects n e le zeros xs k) (inside : j < n) :
    (state n e le h).value j = (state n e le k).value j :=
  (concrete (left.image (fresh u n le)) inside).trans
    (concrete (right.image (fresh u n le)) inside).symm
end JsProof.Test262.IteratorFloat
