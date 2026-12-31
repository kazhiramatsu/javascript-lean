import ObjectIntlTemporalLimitDate
import ObjectIntlTemporalWallPattern
import ObjectArraySearchProbe

/-!
ECMA-262 §§23.1.3, 23.1.3.17. Use the computed ISO weekday
of the civil date, Sunday at index zero. The short weekday in these
English locale data is the first three UTF-16 units. The match in
indexOf uses strict equality and the first hit stops the scan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWeekday
open TemporalLimit (Shape civil)
open Options (ascii)
open NumberSpan (textValue)
open Values (Text)
open TemporalWall (included)

def longNames : List Text :=
  ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"].map ascii

def names (short : Bool) : List Text :=
  if short then longNames.map (·.take 3) else longNames

def day (high : Bool) : Text := (Nat.toDigits 10 (civil .date high).day).map Char.toNat

def position (high : Bool) : Nat :=
  (Temporal.Projection.weekday (civil .date high) % 7).toNat

def spelling (short high) :=
  (ArrayJoin.item (names short) (position high)).getD []

theorem civilWeek : position false = 1 ∧ position true = 6 ∧
    Temporal.Projection.weekday (civil .dateTime false) =
      Temporal.Projection.weekday (civil .date false) := by decide +kernel

def equals (q p : Text) := ArraySearch.equal .indexOf (textValue p) (textValue q)

inductive Stops (f : Text → Bool) : List Text → Nat → Prop
  | head : f x = true → Stops f (x::xs) 0
  | tail : f x = false → Stops f xs i → Stops f (x::xs) (i+1)

def first (f : Text → Bool) : List Text → Option Nat
  | [] => none
  | x::xs => if f x then some 0 else (first f xs).map Nat.succ

theorem stops {f : Text → Bool} {xs i} (hit : first f xs = some i) :
    Stops f xs i := by
  induction xs generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    rw [first] at hit
    cases ok : f x with
    | true =>
      rw [ok,ite_eq_left rfl] at hit
      cases hit
      exact .head ok
    | false =>
      rw [ok,ite_eq_right (by decide : false ≠ true)] at hit
      cases r : first f xs with
      | none => rw [r] at hit;cases hit
      | some j =>
        rw [r] at hit
        cases hit
        exact .tail ok (ih r)

theorem reaches {q : Text} {f : Text → Bool} {xs} (hit : q ∈ xs) (yes : f q = true) :
    ∃ i, Stops f xs i := by
  induction hit with
  | head => exact ⟨0,.head yes⟩
  | @tail x _ _ ih =>
    cases h : f x with
    | true => exact ⟨0,.head h⟩
    | false => obtain ⟨i,later⟩ := ih; exact ⟨i+1,.tail h later⟩

theorem index (short high) :
    Stops (equals (spelling short high)) (names short) (position high) := by
  apply stops
  cases short <;> cases high <;> kernel_rfl

theorem member (short high) : spelling short high ∈ names short := by
  cases short <;> cases high <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

def succeeds (haystack needle : Text) :=
  (Strings.Occurrence.first haystack needle (Strings.Search.clamp haystack .nan)).isSome

theorem someWeekday {subject high short}
    (hit : included subject (spelling short high) = .flag true) :
    ∃ i, Stops (succeeds subject) (names short) i :=
  reaches (member short high) (Values.Datum.flag.inj hit)

theorem days :
    Stops (equals (ascii "19")) [day false,day true] 0 ∧
    Stops (equals (ascii "13")) [day false,day true] 1 :=
  ⟨stops (by kernel_rfl),stops (by kernel_rfl)⟩

end JsProof.Objects.Intl.TemporalWeekday
