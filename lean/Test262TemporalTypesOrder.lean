import Test262TemporalTypesObject

/-!
PrepareCalendarFields uses UTF-16 key order. The partial-object
test reads calendar and timeZone first. Conversion of a negative
day or month, or a non-finite time, stops before the next Get.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

inductive Stage where
  | proceed | range
  deriving Repr, DecidableEq, Lean.ToExpr

def durationKeys : List Part :=
  [.days,.hours,.microseconds,.milliseconds,.minutes,.months,.nanoseconds,.seconds,.weeks,.years]

def timeKeys : List Part := [.hour,.microsecond,.millisecond,.minute,.nanosecond,.second]

def fields (update : Bool) : Family → List Part
  | .date | .monthDay => [.day,.month,.monthCode,.year]
  | .yearMonth => [.month,.monthCode,.year]
  | .time => timeKeys
  | .dateTime => [.day,.hour,.microsecond,.millisecond,.minute,.month,.monthCode,
      .nanosecond,.second,.year]
  | .zonedDateTime => [.day,.hour,.microsecond,.millisecond,.minute,.month,.monthCode,
      .nanosecond,.offset,.second] ++ (if update then [] else [.timeZone]) ++ [.year]
  | _ => []

def order (update : Bool) (f : Family) :=
  (if update then [.calendar,.timeZone] else if f = .time then [] else [.calendar]) ++
    fields update f

def code : Text → Bool
  | [77,48,u] => decide (49 ≤ u ∧ u ≤ 57)
  | [77,49,u] => decide (48 ≤ u ∧ u ≤ 50)
  | _ => false

def numberKey : Part → Bool
  | .timeZone | .calendar | .monthCode | .offset | .era => false
  | _ => true

def convert (k : Part) : Option Atom → Option Stage
  | none => some .proceed
  | some (.int z) =>
    if numberKey k && decide (z.natAbs ≤ 2^53) then
      if (k = .day ∨ k = .month) ∧ z ≤ 0 then some .range else some .proceed
    else none
  | some .inf => if k = .minute then some .range else none
  | some (.text x) =>
    if (k = .timeZone ∧ x = ascii "UTC") ∨ (k = .monthCode ∧ code x = true) ∨
      (k = .calendar ∧ x = ascii "gregory") ∨ (k = .era ∧ x = ascii "ad") ∨
      (k = .offset ∧ x = ascii "+00:00")
    then some .proceed else none

def scan (xs : Bag) : List Part → Option Stage
  | [] => some .proceed
  | k::ks =>
    match convert k (lookup k xs) with
    | none => none
    | some .range => some .range
    | some .proceed => scan xs ks

def admissible (allowed : List Part) : Bag → Bool
  | [] => true
  | (name,_)::xs => decide (name ∈ allowed) && (lookup name xs).isNone && admissible allowed xs

def represents (xs : Bag) (update : Bool) (f : Family) :=
  !xs.isEmpty && admissible (fields update f) xs &&
    (update || decide (f ≠ .zonedDateTime) || (lookup .timeZone xs).isSome)

inductive Result (k : Part) : Option Atom → Stage → Prop where
  | absent : Result k none .proceed
  | exactInt {z} : numberKey k = true → (TemporalConstruct.Literal.integer z).Exact →
      (¬ ((k = .day ∨ k = .month) ∧ z ≤ 0)) → Result k (some (.int z)) .proceed
  | negative {z} : (TemporalConstruct.Literal.integer z).Exact →
      (k = .day ∨ k = .month) → z ≤ 0 → Result k (some (.int z)) .range
  | infinity : k = .minute → Result k (some .inf) .range
  | zero : k = .offset → Result k (some (.text (ascii "+00:00"))) .proceed
  | zone : k = .timeZone → Result k (some (.text (ascii "UTC"))) .proceed
  | gregory : k = .calendar → Result k (some (.text (ascii "gregory"))) .proceed
  | ad : k = .era → Result k (some (.text (ascii "ad"))) .proceed
  | month {x} : k = .monthCode → code x = true → Result k (some (.text x)) .proceed

theorem converted {k v stage} (ok : convert k v = some stage) : Result k v stage := by
  cases v with
  | none => cases ok; exact .absent
  | some a =>
    cases a with
    | inf =>
      rw [convert] at ok
      split at ok
      · cases ok; exact .infinity (by assumption)
      · cases ok
    | text x =>
      rw [convert] at ok
      split at ok
      · next valid =>
        cases ok
        rcases valid with ⟨name,rfl⟩|⟨name,b⟩|⟨name,rfl⟩|⟨name,rfl⟩|⟨name,rfl⟩
        · exact .zone name
        · exact .month name b
        · exact .gregory name
        · exact .ad name
        · exact .zero name
      · cases ok
    | int z =>
      rw [convert] at ok
      split at ok
      · next valid =>
        rw [Bool.and_eq_true] at valid
        have exactZ := TemporalConstruct.Literal.exact_value (x := .integer z) valid.2
        split at ok
        · next neg => cases ok; exact .negative exactZ neg.1 neg.2
        · cases ok; exact .exactInt valid.1 exactZ (by assumption)
      · cases ok

end JsProof.Test262.TemporalTypes
