import Test262TemporalTransferStore
import Test262TemporalTypesTrace
import ObjectTemporalExactDifference

/-!
PrepareCalendarFields reads the converted time zone before year. A
rejection at that step cannot be explained by any later date operation.
All numeric fields are exact, and a missing clock field defaults to zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)

inductive Kind where
  | create | compare | equal | since | until
  deriving DecidableEq, Lean.ToExpr

def Kind.op : Kind → TemporalInvalid.Op
  | .create => .fromString
  | .compare => .compare
  | .equal => .equals
  | .since => .since
  | .until => .until

def Kind.site (k : Kind) : Site := ⟨.zonedDateTime,k.op⟩

structure Civil where
  date : Date
  hour : Option Nat := none
  minute : Option Nat := none
  deriving DecidableEq, Lean.ToExpr

def Civil.clock (d : Civil) : Time :=
  {hour := d.hour.getD 0, minute := d.minute.getD 0}

def Civil.ns (d : Civil) (z : Zone) := d.date.utc d.clock - zoneNS z

def Civil.base (d : Civil) : Bag :=
  [(.day,.int d.date.day),(.month,.int d.date.month),(.year,.int d.date.year)]

def Civil.fields (d : Civil) : Bag :=
  let xs := match d.hour with
    | none => d.base
    | some h => (.hour,Atom.int h) :: d.base
  match d.minute with
  | none => xs
  | some m => (.minute,.int m) :: xs

def Civil.bag (d : Civil) (x : Text) : Bag := (.timeZone,.text x) :: d.fields

def beforeZone : List Part := [.calendar,.day,.hour,.microsecond,.millisecond,.minute,
  .month,.monthCode,.nanosecond,.offset,.second]

theorem order : TemporalTypes.order false .zonedDateTime = beforeZone ++ [.timeZone,.year] := rfl

def Civil.admitted (d : Civil) (x : Text) :=
  d.date.dateTime d.clock &&
  decide (TemporalTypes.scan (d.bag x) beforeZone = some .proceed) &&
  decide (TemporalTypes.scan (d.bag x) [.year] = some .proceed)

structure Numeric (d : Civil) (x : Text) : Prop where
  year : TemporalTypes.lookup .year (d.bag x) = some (.int d.date.year)
  month : TemporalTypes.lookup .month (d.bag x) = some (.int d.date.month)
  day : TemporalTypes.lookup .day (d.bag x) = some (.int d.date.day)
  hour : TemporalTypes.lookup .hour (d.bag x) = d.hour.map (fun n => .int n)
  minute : TemporalTypes.lookup .minute (d.bag x) = d.minute.map (fun n => .int n)
  zone : TemporalTypes.lookup .timeZone (d.bag x) = some (.text x)
  absent : ∀ p, p ∈ [Part.calendar,.microsecond,.millisecond,.monthCode,.nanosecond,.offset,.second] →
    TemporalTypes.lookup p (d.bag x) = none

theorem numeric (d : Civil) (x : Text) : Numeric d x := by
  cases d with
  | mk date hour minute =>
    cases hour <;> cases minute <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    all_goals
      intro p h
      simp only [List.mem_cons,List.not_mem_nil] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | rfl | cases h

theorem recover {d : Civil} {z : Zone} :
    d.ns z + zoneNS z = d.date.utc d.clock := Int.sub_add_cancel _ _

end JsProof.Test262.TemporalZoneBag
