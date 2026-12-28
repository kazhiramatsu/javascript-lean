import ObjectTemporalConstrainShift
import ObjectTemporalConstrainOptions
import Test262TemporalTypesRead
import Test262TemporalHelpers

/-!
Plain data properties in the ISO and UTC subset. ToPositiveInteger
checks the month and day during preparation. Time components are
integral Numbers and can be negative. An update preserves every
unspecified component. A numeric month replaces the old month code.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open Rounding (Civil)

abbrev Parts := TemporalTypes.Bag

def dateKeys (f : Family) : List Part :=
  match f with
  | .date => [.year,.month,.day]
  | .yearMonth => [.year,.month]
  | .monthDay => [.month,.day]
  | .time => TemporalTypes.timeKeys
  | .dateTime | .zonedDateTime => [.year,.month,.day] ++ TemporalTypes.timeKeys
  | _ => []

def complete (xs : Parts) (f : Family) : Bool :=
  let has := fun (k : Part) => (TemporalTypes.lookup k xs).isSome
  match f with
  | .time => !xs.isEmpty
  | .date | .dateTime => has .year && has .month && has .day
  | .yearMonth => has .year && has .month
  | .monthDay => has .month && has .day
  | _ => false

def numeric (xs : Parts) (k : Part) (fallback : Nat) : Nat :=
  match TemporalTypes.lookup k xs with
  | some (.int n) => n.toNat
  | _ => fallback

def year (xs : Parts) (old : Int) :=
  match TemporalTypes.lookup .year xs with
  | some (.int n) => n
  | _ => old

def patch (xs : Parts) (a : Civil) : Civil :=
  let d := a.date
  let t := a.time
  ⟨Constrain.date ⟨year xs d.year,numeric xs .month d.month,numeric xs .day d.day⟩,
    clock ⟨numeric xs .hour t.hour,numeric xs .minute t.minute,numeric xs .second t.second,
      numeric xs .millisecond t.millisecond,numeric xs .microsecond t.microsecond,
      numeric xs .nanosecond t.nanosecond⟩⟩

def initial : Civil := ⟨⟨1972,1,1⟩,{}⟩

def reference (f : Family) (a : Civil) : Bool :=
  match f with
  | .monthDay => decide (a.date.year = 1972)
  | .yearMonth => decide (a.date.day = 1)
  | _ => true

def combinations (f : Family) (update : Bool) (xs : Parts) (a : Civil) :=
  !xs.isEmpty && TemporalTypes.admissible (dateKeys f) xs &&
  decide (TemporalTypes.scan xs (TemporalTypes.order update f) = some .proceed) &&
  (update || complete xs f) && reference f a

def fields (f : Family) (update : Bool) (xs : Parts) (a : Civil) : Option Payload := do
  guard (combinations f update xs a)
  finish f (patch xs a)

structure Regulated (f : Family) (update : Bool) (xs : Parts) (a : Civil) (v : Payload) : Prop where
  someKey : (!xs.isEmpty) = true
  only : TemporalTypes.admissible (dateKeys f) xs = true
  scan : TemporalTypes.scan xs (TemporalTypes.order update f) = some .proceed
  required : update = true ∨ complete xs f = true
  standard : reference f a = true
  result : Returned f (patch xs a) v

theorem regulated {f update xs a v} (h : fields f update xs a = some v) :
    Regulated f update xs a v := by
  obtain ⟨_,valid,done⟩ := Assign.bind_some_iff.mp h
  unfold guard at valid
  split at valid
  · rename_i ok
    simp only [combinations,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2,returned_iff.mp done⟩
  · cases valid

theorem default_fields (a : Civil) (d : a.date.valid = true) (t : a.time.valid = true) :
    patch [] a = a := by
  simp only [patch,numeric,year,TemporalTypes.lookup,unchanged_date d,unchanged_clock t]

end JsProof.Test262.TemporalDefault
