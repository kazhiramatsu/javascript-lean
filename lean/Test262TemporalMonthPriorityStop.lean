import Test262TemporalMonthPriorityYear

/-!
Abrupt completions in PrepareCalendarFields. Split the exact Get sequence at the numeric month or monthCode, or reach year and establish the symbol-to-number TypeError for every primitive codec.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

inductive Stop (w : World S) (i n : Nat) (f : Family) (xs : Bag) : Fault → Prop where
  | malformed : TemporalISOResolution.Malformed w i f xs → Stop w i n f xs .range
  | year : keys f = beforeYear f ++ [.year] → Access w i xs (beforeYear f) →
      YearRead w i n → (∀ c : Strings.Codec, c.asNumber (.symbol n) = some .typeError) →
      Stop w i n f xs .type

def priority (f : Family) (xs : Bag) (err : Fault) :=
  TemporalISOResolution.present xs .year &&
    (if TemporalISOResolution.early f xs then decide (err = .range)
     else scan xs (beforeYear f) && decide (err = .type))

theorem stopped (c : Clean r w) (h : supported f = true) (held : Held r n i xs w)
    (ok : priority f xs fault = true) : Stop w i n f xs fault := by
  rw [priority,Bool.and_eq_true] at ok
  have result := ok.2
  split at result
  · next bad =>
    rw [of_decide_eq_true result]
    rw [TemporalISOResolution.early,Bool.and_eq_true,Bool.and_eq_true] at bad
    exact .malformed ⟨TemporalISOResolution.cut h,held.access c (earlier h) bad.1.2,
      held.read c (by decide),TemporalISOResolution.malformed_text bad.2⟩
  · rw [Bool.and_eq_true] at result
    rw [of_decide_eq_true result.2]
    exact .year (year_is_last h) (held.access c (year_not_before h) result.1)
      (held.last ok.1) (fun _ => rfl)

def beforeMonth (f : Family) := (keys f).takeWhile (fun k => decide (k ≠ .month))

theorem cut (h : supported f = true) :
    ∃ rest, keys f = beforeMonth f ++ .month :: .monthCode :: rest := by
  cases f <;> first | cases h | skip
  all_goals exact ⟨_,rfl⟩

/-- A numeric zero already fails the positive-integer conversion. It
    precedes the monthCode Get even if the code would fail as well. -/
def negative (f : Family) (xs : Bag) (err : Fault) :=
  scan xs (beforeMonth f) &&
  decide (TemporalTypes.convert .month (TemporalTypes.lookup .month xs) = some .range) &&
  decide (err = .range)

structure Negative (w : World S) (i : ObjectId) (f : Family) (xs : Bag) (err : Fault) : Prop where
  order : ∃ rest, keys f = beforeMonth f ++ .month :: .monthCode :: rest
  prior : Access w i xs (beforeMonth f)
  last : TemporalTypes.Seen w i .month (TemporalTypes.lookup .month xs)
  positive : TemporalTypes.Result .month (TemporalTypes.lookup .month xs) .range
  expected : err = .range

theorem nonpositive (c : Clean r w) (h : supported f = true) (held : Stored r xs i w)
    (ok : negative f xs fault = true) : Negative w i f xs fault := by
  rw [negative,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨cut h,reads held c ok.1.1,held.read c _,TemporalTypes.converted
    (of_decide_eq_true ok.1.2),of_decide_eq_true ok.2⟩

end JsProof.Test262.TemporalMonthPriority
