import Test262TemporalAliasSyntax

/-!
For a matching pair both conversions recover the same represented day
or instant. Require the whole value, calendar and family to agree. An
equal epoch count alone would not establish equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

def calendarOK (x : Cell) (expected : Text) :=
  TemporalGetter.registered "calendarId" (TemporalAPI.getters x.family.name) &&
    decide (expected = Alias.ascii x.calendar.name)

def method (f : Family) (proto : Bool) (key : String) :=
  TemporalBuiltin.Target.method f.name proto key

def evaluate (pair : Pair) (f : Family) : Option Cell := do
  let x ← build pair.bag
  guard (x.family = f ∧ matching f pair.string x)
  return x

def check : Program → Bool
  | .direct a id b next =>
    ((construct a).any fun x => calendarOK x id) &&
    ((construct b).any fun y => calendarOK y next)
  | .replace q arg id =>
    (construct q).any fun x => (method q.family true "withCalendar").admitted &&
      ((Alias.resolve arg).any fun c => calendarOK {x with calendar := c} id)
  | .fromBoth pair f id =>
    (method f false "from").admitted &&
      ((evaluate pair f).any fun x => calendarOK x id)
  | .compareBoth q pair op =>
    (method q.family true op.name).admitted &&
      ((construct q).any fun x => (evaluate pair q.family).any fun y => decide (x = y))

structure Shared (pair : Pair) (f : Family) (x : Cell) : Prop where
  bag : Built pair.bag x
  family : x.family = f
  string : Matches f pair.string x

theorem shared {pair : Pair} {f : Family} {x : Cell} (ok : evaluate pair f = some x) :
    Shared pair f x := by
  obtain ⟨y,hit,h⟩ := unpack ok
  by_cases yes : y.family = f ∧ matching f pair.string y
  · simp only [guard,yes] at h
    cases h
    exact ⟨built hit,yes.1,matchesText yes.2⟩
  · simp only [guard,yes,ite_false] at h
    cases h

structure CalendarResult (x : Cell) (expected : Text) : Prop where
  getter : "calendarId" ∈ TemporalAPI.getters x.family.name
  value : expected = Alias.ascii x.calendar.name

theorem reported {x : Cell} {id : Text} (ok : calendarOK x id) :
    CalendarResult x id :=
  ⟨TemporalGetter.member (Bool.and_eq_true_iff.mp ok).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2⟩

theorem someOfAny {p : α → Bool} {o : Option α} (ok : o.any p) : ∃ x, o = some x ∧ p x := by
  cases o with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

end JsProof.Test262.TemporalAlias
