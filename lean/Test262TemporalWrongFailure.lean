import Test262TemporalWrongWitness

/-!
The time record requires at least one unit. A missing timeZone stops
PrepareCalendarFields. Date-like inputs with no fields reach the ISO
year/day checks after GetTemporalOverflowOption. Only that branch may
inspect the option. An invalid string instead fails during ISO parsing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}
variable {v opt : V} {fn : ObjectId} {f : Fault}

inductive Overflow (w : World S) : V → Prop where
  | omitted : Options.parameter .optional .undef = .normal .empty → Overflow w .undef
  | present {i x} : Options.parameter .optional (.object i) = .normal (.object i) →
      IntrinsicOwn.Reads w.heap i (key "overflow") (.primitive (.text x)) →
      Options.read false x .overflow = .next → Overflow w (.object i)

inductive Missing (w : World S) (opt : V) : Target → Prop where
  | clock : TemporalTypes.timeKeys.all (fun k => (TemporalTypes.lookup k []).isNone) = true →
      Missing w opt .time
  | zone : untilMissing .zonedDateTime ++ [.year] = order .zonedDateTime →
      TemporalTypes.lookup .timeZone [] = none → Missing w opt .zonedDateTime
  | year {t : Target} : (t = .date ∨ t = .dateTime ∨ t = .yearMonth) → Overflow w opt →
      TemporalTypes.lookup .year [] = none → Missing w opt t
  | day : Overflow w opt → TemporalTypes.lookup .day [] = none → Missing w opt .monthDay

theorem missing (t : Target) (valid : Overflow w opt) : Missing w opt t := by
  cases t with
  | time => exact .clock rfl
  | zonedDateTime => exact .zone zoned rfl
  | date => exact .year (.inl rfl) valid rfl
  | dateTime => exact .year (.inr (.inl rfl)) valid rfl
  | yearMonth => exact .year (.inr (.inr rfl)) valid rfl
  | monthDay => exact .day valid rfl

inductive Failure (w : World S) (route : Route) (opt : V) : V → Fault → Prop where
  | primitive {x} : Like.Rejected route x w.heap → Failure w route opt x .type
  | text {x g} :
      Like.split route (.primitive (.text x)) = .normal (.parse route.target x) →
      ISO.target (owner route.target) = some g → ISO.Blocked g x →
      Failure w route opt (.primitive (.text x)) .range
  | bare {i : ObjectId} : Like.split route (.object i) = .normal (.object route.target i) →
      w.internal i = none → Reads w i (untilMissing route.target) → Missing w opt route.target →
      Failure w route opt (.object i) .type
  | brand {j g : ObjectId} : Like.split route (.object j) = .normal (.object route.target j) →
      AccessorFailure w route.target j g → Failure w route opt (.object j) .type

def badString (t : Target) (x : Text) :=
  (ISO.target (owner t)).any (fun g => ISO.rejects g x)

theorem stringError (w : World S) (opt : V) {x : Text} (ok : badString route.target x = true) :
    Failure w route opt (.primitive (.text x)) .range := by
  cases hit : ISO.target (owner route.target) with
  | none => rw [badString,hit] at ok; cases ok
  | some g =>
    rw [badString,hit] at ok
    exact .text rfl hit (ISO.blocked ok)

theorem blankError (route : Route) (valid : Overflow w opt) (h : Blank w i) :
    Failure w route opt (.object i) .type :=
  .bare rfl h.slot (reads _ fun k _ => h.absent k) (missing _ valid)

end JsProof.Test262.TemporalWrong
