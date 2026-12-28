import Test262TemporalRecordEntry

/-!
Compute the result from the converted value and the evaluated other
operand. Comparisons and date differences require coincident coordinates.
The readback of a returned calendar remains a separate assertion even
when the helper already observed the same object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
variable {a : Attempt} {b : Option Fixture} {item : Operand} {p : Payload}

def invoke (s : Site) (v : ISO.Reading) (b : Option Fixture) (a : Attempt) :
    Option ISO.Result :=
  match a with
  | .direct => some (.value v)
  | .compare first _ =>
    match peer b a with
    | some payload =>
      let other : ISO.Reading := ⟨payload,.utc⟩
      if first then ISO.compareEqual v other else ISO.compareEqual other v
    | none => none
  | .receiver =>
    match peer b a with
    | some payload => TemporalText.applyMember s.op ⟨payload,.utc⟩ v
    | none => none
  | _ => none

def hasCalendar : Family → Bool
  | .date | .dateTime | .monthDay | .yearMonth | .zonedDateTime => true
  | _ => false

def acceptsResult : Expect → ISO.Result → Bool
  | .calendar id,.value v => hasCalendar v.payload.family && decide (id = ISO.isoId)
  | e,res => TemporalText.matchesAnswer none e res

structure Assertion where
  target : Expect
  interpolate : Bool
  deriving Lean.ToExpr

structure Step where
  attempt : Attempt
  tests : List Assertion
  deriving Lean.ToExpr

def helperOK (helpers : Bool) (step : Step) :=
  step.tests.all fun test => !test.target.usesHelper || helpers

def checkStep (s : Site) (v : ISO.Reading) (b : Option Fixture) (step : Step) :=
  TemporalCalendar.legal s b step.attempt && !step.tests.isEmpty &&
  match invoke s v b step.attempt with
  | none => false
  | some answer => answer.valid && step.tests.all (fun test => acceptsResult test.target answer)

structure Passed (s : Site) (v : ISO.Reading) (b : Option Fixture) (step : Step) (answer : ISO.Result) :
    Prop where
  legal : TemporalCalendar.legal s b step.attempt = true
  tested : step.tests.isEmpty = false
  result : invoke s v b step.attempt = some answer
  valid : answer.valid = true
  matched : ∀ check, check ∈ step.tests → acceptsResult check.target answer = true

variable {step : Step} {answer : ISO.Result}

theorem passed (ok : checkStep s val b step = true) : ∃ answer, Passed s val b step answer := by
  rw [checkStep,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨legal,tests⟩,rest⟩ := ok
  cases hit : invoke s val b step.attempt with
  | none => rw [hit] at rest; cases rest
  | some res =>
    rw [hit] at rest
    exact ⟨res,legal,tests,hit,(Bool.and_eq_true _ _ |>.mp rest).1,
      (Values.checked_all _ _).mp (Bool.and_eq_true _ _ |>.mp rest).2⟩

theorem Passed.unique {other} (h : Passed s val b step answer) (g : Passed s val b step other) :
    answer = other := Option.some.inj (h.result.symm.trans g.result)

theorem Passed.helper {x fn xs} {v : ISO.Reading} (h : Passed s val b step answer)
    (mem : x ∈ step.tests) (kind : x.target = .helper fn xs) (value : answer = .value v) :
    TemporalHelpers.Matches v.payload fn xs := by
  have read := h.matched x mem
  rw [kind,value] at read
  exact TemporalHelpers.matches_check read

theorem Passed.calendar {x text} {v : ISO.Reading} (h : Passed s val b step answer)
    (mem : x ∈ step.tests) (kind : x.target = .calendar text) (value : answer = .value v) :
    hasCalendar v.payload.family = true ∧ text = ISO.isoId := by
  have read := h.matched x mem
  rw [kind,value,acceptsResult,Bool.and_eq_true,decide_eq_true_eq] at read
  exact read

end JsProof.Test262.TemporalRecord
