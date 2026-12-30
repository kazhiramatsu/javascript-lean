import Test262TemporalFieldOrderAccess
import Test262TemporalPrecisionBag

/-!
ISO CalendarResolveFields for five Temporal.from conversions. The missing year for month-day uses the leap year 1972. Year-month supplies day one. Only exact numeric fields and UTC zones pass preparation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)

structure Trial where
  fields : Bag
  reject : Bool
  expected : Fault
  deriving Lean.ToExpr

structure Program where
  family : Family
  trials : List Trial
  deriving Lean.ToExpr

def site (f : Family) : Site := ⟨f,.fromString⟩

def keys (f : Family) := TemporalTypes.order false f

def leading (f : Family) := (keys f).takeWhile (fun k => decide (k ≠ .monthCode))

def supported : Family → Bool
  | .date | .dateTime | .zonedDateTime | .yearMonth | .monthDay => true
  | _ => false

theorem cut {f : Family} (ok : supported f = true) :
    ∃ rest, keys f = leading f ++ .monthCode :: rest := by
  cases f <;> first | cases ok | skip
  all_goals exact ⟨_,rfl⟩

def shape (f : Family) (xs : Bag) :=
  supported f && TemporalTypes.represents xs false f &&
    TemporalTypes.admissible [.year,.month,.monthCode,.day,.hour,.timeZone] xs

def present (xs : Bag) (k : Part) := (TemporalTypes.lookup k xs).isSome

def integer (xs : Bag) (k : Part) (defaultValue : Int) : Int :=
  match TemporalTypes.lookup k xs with
  | some (.int z) => z
  | _ => defaultValue

def required (f : Family) (xs : Bag) :=
  (decide (f = .monthDay) || present xs .year) &&
  (decide (f = .yearMonth) || present xs .day) &&
  (present xs .month || present xs .monthCode)

def parsed (xs : Bag) : Option Code :=
  match TemporalTypes.lookup .monthCode xs with
  | some (.text s) => parseCode s
  | _ => none

/-- Run only after required fields and syntax have been checked. -/
def month (xs : Bag) : Option Nat := do
  let n := (integer xs .month 0).toNat
  if !present xs .monthCode then return n
  let code ← parsed xs
  let m ← code.iso
  guard (!present xs .month || decide (n = m))
  return m

def date (xs : Bag) (m : Nat) : Objects.Temporal.Date :=
  ⟨integer xs .year 1972,m,(integer xs .day 1).toNat⟩

def malformed (xs : Bag) : Bool :=
  match TemporalTypes.lookup .monthCode xs with
  | some (.text s) => (parseCode s).isNone
  | _ => false

theorem malformed_text {xs : Bag} (bad : malformed xs = true) :
    ∃ s, TemporalTypes.lookup .monthCode xs = some (.text s) ∧ parseCode s = none := by
  unfold malformed at bad
  split at bad
  · exact ⟨_,by assumption,Option.isNone_iff_eq_none.mp bad⟩
  · cases bad

end JsProof.Test262.TemporalISOResolution
