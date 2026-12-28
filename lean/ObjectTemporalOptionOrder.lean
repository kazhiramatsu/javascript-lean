import ObjectTemporalOptions

/-!
Temporal Stage 4. Each independent string conversion precedes
algorithmic unit validation. For instance a valid date unit in an
Instant difference fails later than an unknown spelling. The plan
ends before any rounding, calendar arithmetic or formatting.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Options
open Values (Text)

inductive Kind where
  | difference | round | total | display | addition | patch | interpret | factory
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Step where
  | get (key : Field)
  | validate (key : Field) (group : Group)
  deriving DecidableEq, Repr, Lean.ToExpr

def Step.field : Step → Field
  | .get k | .validate k _ => k

def diff (g : Group) : List Step :=
  [.get .largestUnit, .get .roundingIncrement, .get .roundingMode, .get .smallestUnit,
   .validate .largestUnit g, .validate .smallestUnit g]

def roundTime (g : Group) : List Step :=
  [.get .roundingIncrement, .get .roundingMode, .get .smallestUnit, .validate .smallestUnit g]

def readOrder : Kind → Family → Option (List Step)
  | .factory,.date | .factory,.dateTime | .factory,.time | .factory,.monthDay | .factory,.yearMonth =>
    some [.get .overflow]
  | .factory,.zonedDateTime => some [.get .disambiguation,.get .offset,.get .overflow]
  | .addition,.date | .addition,.dateTime | .addition,.yearMonth | .addition,.zonedDateTime =>
    some [.get .overflow]
  | .patch,.date | .patch,.dateTime | .patch,.time | .patch,.monthDay | .patch,.yearMonth =>
    some [.get .overflow]
  | .patch,.zonedDateTime => some [.get .disambiguation,.get .offset,.get .overflow]
  | .interpret,.dateTime => some [.get .disambiguation]
  | .difference,.date => some (diff .dates)
  | .difference,.yearMonth => some (diff .months)
  | .difference,.instant | .difference,.time => some (diff .times)
  | .difference,.dateTime | .difference,.zonedDateTime => some (diff .all)
  | .round,.instant | .round,.time => some (roundTime .times)
  | .round,.dateTime | .round,.zonedDateTime => some (roundTime .dayTime)
  | .round,.duration =>
    some [.get .largestUnit,.get .relativeTo,.get .roundingIncrement,.get .roundingMode,
      .get .smallestUnit,.validate .smallestUnit .all]
  | .total,.duration => some [.get .relativeTo,.get .unit,.validate .unit .all]
  | .display,.date | .display,.yearMonth | .display,.monthDay => some [.get .calendarName]
  | .display,.duration =>
    some [.get .fractionalSecondDigits,.get .roundingMode,.get .smallestUnit,
      .validate .smallestUnit .secondTime]
  | .display,.instant =>
    some [.get .fractionalSecondDigits,.get .roundingMode,.get .smallestUnit,
      .get .timeZone,.validate .smallestUnit .minuteTime]
  | .display,.time =>
    some [.get .fractionalSecondDigits,.get .roundingMode,.get .smallestUnit,
      .validate .smallestUnit .minuteTime]
  | .display,.dateTime =>
    some [.get .calendarName,.get .fractionalSecondDigits,.get .roundingMode,.get .smallestUnit,
      .validate .smallestUnit .minuteTime]
  | .display,.zonedDateTime =>
    some [.get .calendarName,.get .fractionalSecondDigits,.get .offset,.get .roundingMode,
      .get .smallestUnit,.get .timeZoneName,.validate .smallestUnit .minuteTime]
  | _,_ => none

abbrev Lookup := Field → Option Text

def Step.check (k : Kind) (lookup : Lookup) (s : Step) : Decision :=
  match lookup s.field with
  | none =>
    match s with
    | .get .unit => .unknown
    | _ => .next
  | some x =>
    match s with
    | .get key => read (decide (k = .display)) x key
    | .validate key g => Options.validate key x g

/-- Return only a witnessed first error. Exhausting the plan and
    encountering an unsupported conversion both give no such witness. -/
def errorAt (k : Kind) (lookup : Lookup) : List Step → Option Step
  | [] => none
  | s::ss =>
    match s.check k lookup with
    | .next => errorAt k lookup ss
    | .outOfRange => some s
    | .unknown => none

def untilError (k : Kind) (lookup : Lookup) : List Step → List Field
  | [] => []
  | s::ss =>
    let more := if s.check k lookup = .next then untilError k lookup ss else []
    match s with
    | .get key => key :: more
    | .validate _ _ => more

inductive First (k : Kind) (lookup : Lookup) : List Step → Step → Prop where
  | hit {s : Step} {ss} : s.check k lookup = .outOfRange → First k lookup (s::ss) s
  | more {s : Step} {ss err} : s.check k lookup = .next → First k lookup ss err →
      First k lookup (s::ss) err

variable {k : Kind} {lookup : Lookup} {xs : List Step} {err : Step}

theorem first_error : errorAt k lookup xs = some err ↔ First k lookup xs err := by
  constructor
  · induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      rw [errorAt]
      cases e : x.check k lookup with
      | next => exact fun ok => .more e (ih ok)
      | outOfRange => intro ok; cases ok; exact .hit e
      | unknown => intro bad; cases bad
  · intro h
    induction h with
    | hit eq => rw [errorAt,eq]
    | more eq _ ih => rw [errorAt,eq]; exact ih

theorem First.unique {other} (h : First k lookup xs err) (g : First k lookup xs other) :
    err = other :=
  Option.some.inj ((first_error.mpr h).symm.trans (first_error.mpr g))

theorem First.invalid (h : First k lookup xs err) :
    err.check k lookup = .outOfRange := by
  induction h with
  | hit eq => exact eq
  | more _ _ ih => exact ih

theorem First.readValue (h : First k lookup xs err) :
    ∃ x, lookup err.field = some x := by
  have e := h.invalid
  unfold Step.check at e
  split at e
  · split at e <;> cases e
  · next x p => exact ⟨x,p⟩

end JsProof.Objects.Temporal.Options
