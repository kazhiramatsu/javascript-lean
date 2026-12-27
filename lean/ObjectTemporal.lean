import ObjectModel

/-!
Temporal Stage 4, 21 December 2026, §§3–10. RequireInternalSlot
operates on the original receiver. A prototype or a Proxy whose target
is branded does not acquire that target's internal slots. An operation
which unconditionally throws, such as valueOf, skips this test.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Temporal

inductive Family where
  | instant | date | time | dateTime | yearMonth | monthDay | zonedDateTime | duration
  deriving Repr, DecidableEq, Lean.ToExpr

def Family.name : Family → String
  | .instant => "Instant"
  | .date => "PlainDate"
  | .time => "PlainTime"
  | .dateTime => "PlainDateTime"
  | .yearMonth => "PlainYearMonth"
  | .monthDay => "PlainMonthDay"
  | .zonedDateTime => "ZonedDateTime"
  | .duration => "Duration"

def Family.fromName : String → Option Family
  | "Instant" => some .instant
  | "PlainDate" => some .date
  | "PlainTime" => some .time
  | "PlainDateTime" => some .dateTime
  | "PlainYearMonth" => some .yearMonth
  | "PlainMonthDay" => some .monthDay
  | "ZonedDateTime" => some .zonedDateTime
  | "Duration" => some .duration
  | _ => none

theorem Family.roundtrip (f : Family) : Family.fromName f.name = some f := by cases f <;> rfl

theorem Family.unique {a b : Family} (eq : a.name = b.name) : a = b :=
  Option.some.inj (a.roundtrip.symm.trans ((congrArg fromName eq).trans b.roundtrip))

-- Membership represents one of the eight [[InitializedTemporal…]] slots.
-- Distinct slots may coexist in a general heap. None of the rules assumes
-- that a JS property with the slot name carries any privilege.
abbrev Slots := ObjectId → Family → Bool

def carries (slots : Slots) (f : Family) : Value → Bool
  | .object i => slots i f
  | _ => false

inductive Gate where
  | require (f : Family)
  | unconditional
  deriving Repr, DecidableEq, Lean.ToExpr

def Gate.allows (slots : Slots) (self : Value) : Gate → Bool
  | .require f => carries slots f self
  | .unconditional => false

variable {S A : Type} {slots : Slots} {self : Value} {gate : Gate} {h : Heap S}

def enter (slots : Slots) (gate : Gate) (self : Value) (args : List Value) (h : Heap S)
    (next : ObjectId → List Value → Heap S → Option (Outcome S A)) : Option (Outcome S A) :=
  match self with
  | .object i =>
    if gate.allows slots self then next i args h else some (.typeError,h)
  | _ => some (.typeError,h)

theorem rejected (bad : gate.allows slots self = false) (args : List Value) (h : Heap S)
    (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    enter slots gate self args h k = some (.typeError,h) := by
  cases self with
  | object _ => rw [enter,bad]; rfl
  | _ => rfl

theorem accepted {f i} (ready : slots i f = true) (args : List Value) (h : Heap S)
    (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    enter slots (.require f) (.object i) args h k = k i args h := by
  rw [enter,Gate.allows,carries,ready]; rfl

theorem rejected_iff (args : List Value) (h : Heap S) :
    (∀ k : ObjectId → List Value → Heap S → Option (Outcome S A),
       enter slots gate self args h k = some (.typeError,h)) ↔
    gate.allows slots self = false := by
  constructor
  · intro all
    cases gate with
    | unconditional => rfl
    | require f =>
      cases self with
      | object i =>
        cases yes : slots i f with
        | false => exact yes
        | true =>
          have no := all (fun _ _ _ => none)
          rw [accepted yes] at no
          cases no
      | _ => rfl
  · exact fun no => rejected no args h

theorem valueOf (slots : Slots) (self : Value) (args : List Value) (h : Heap S)
    (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    enter slots .unconditional self args h k = some (.typeError,h) :=
  rejected rfl args h k

theorem not_inherited {parent child : ObjectId} {o : Object} {f : Family}
    (_link : h.node child = some o) (_proto : o.prototype = some parent)
    (_initialized : slots parent f = true) (bare : slots child f = false)
    (args : List Value) (k : ObjectId → List Value → Heap S → Option (Outcome S A)) :
    enter slots (.require f) (.object child) args h k = some (.typeError,h) :=
  rejected (gate := .require f) (slots := slots) (self := .object child) bare args h k

end JsProof.Objects.Temporal
