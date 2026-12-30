import Test262TemporalOverflowReadSplice

/-!
Check the input fields before regulation. A duplicate or malformed field, a missing required field or failed conversion cannot count as an overflow error. The same data under constrain must produce a regular payload.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

open TemporalInlineOptions (factory constructed mapped)
open TemporalDefault (year numeric initial)

def rawDate (record : TemporalTypes.Bag) : Date :=
  let xs := mapped record
  ⟨year xs initial.date.year,numeric xs .month initial.date.month,numeric xs .day initial.date.day⟩

def calendar : Family → Bool
  | .date | .dateTime | .yearMonth | .monthDay | .zonedDateTime => true
  | _ => false

def rejected (record : TemporalTypes.Bag) : Bool :=
  !(rawDate record).valid

def regulate (record : TemporalTypes.Bag) (overflow : Text) : Option Date :=
  if overflow = ascii "constrain" then some (Constrain.date (rawDate record))
  else if overflow = ascii "reject" then
    if (rawDate record).valid then some (rawDate record) else none
  else none

structure Conflict (f : Family) (record : TemporalTypes.Bag) : Prop where
  form : calendar f = true
  scanned : TemporalTypes.scan record (TemporalTypes.order false f) = some .proceed
  ready : ∃ constrained, TemporalInlineOptions.Constructed f record constrained
  invalid : (rawDate record).valid = false
  reject : regulate record (ascii "reject") = none
  constrain : regulate record (ascii "constrain") = some (Constrain.date (rawDate record))

theorem conflict {record} (use : calendar f = true) (ok : (factory f record).isSome)
    (bad : rejected record) : Conflict f record := by
  cases eq : factory f record with
  | none => rw [eq] at ok; cases ok
  | some answer =>
    have made := constructed eq
    have invalid : (rawDate record).valid = false := by
      cases h : (rawDate record).valid with
      | false => rfl
      | true => rw [rejected,h] at bad; cases bad
    refine ⟨use,made.converted,⟨_,made⟩,invalid,?_,rfl⟩
    have neq : ascii "reject" ≠ ascii "constrain" := by decide
    rw [regulate,ite_eq_right neq,ite_eq_left rfl,invalid]
    rfl

def labels (x : Series) := x.expected.map fun s => Objects.Value.primitive (.text s)

def approved (x : Series) : Bool :=
  calendar x.family && decide (x.primitive ≤ 9007199254740991) &&
  decide ((labels x).length ≤ Arrays.maxLength) &&
  (factory x.family x.record).isSome && rejected x.record &&
  match ISO.convert x.family x.text, collect x.bag (order x.family) with
  | some v,some es => TemporalDefault.agrees v.payload x.test &&
    TemporalObserved.agrees (es.map Event.label) x.expected
  | _,_ => false

structure Accepted (x : Series) (v : ISO.Reading) (events : List Event) : Prop where
  literal : x.primitive ≤ 9007199254740991
  size : (labels x).length ≤ Arrays.maxLength
  parsed : ISO.Parsed x.family x.text v
  result : TemporalDefault.Matches v.payload x.test
  reads : Taking x.bag (order x.family) events
  compare : events.map Event.label = x.expected
  contradiction : Conflict x.family x.record

theorem accepted (ok : approved x = true) : ∃ v es, Accepted x v es := by
  unfold approved at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨form,lit⟩,size⟩,made⟩,bad⟩,rest⟩ := ok
  split at rest
  · rename_i v es first last
    rw [Bool.and_eq_true] at rest
    exact ⟨v,es,lit,size,ISO.parsed first,TemporalDefault.matched rest.1,taken last,
      TemporalObserved.agrees_iff.mp rest.2,conflict form made bad⟩
  · cases rest

end JsProof.Test262.TemporalOverflowRead
