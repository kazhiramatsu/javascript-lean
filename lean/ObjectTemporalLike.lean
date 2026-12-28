import ObjectTemporal

/-!
The common input split in ToTemporalDate, ToTemporalDateTime,
ToTemporalTime, ToTemporalYearMonth, ToTemporalMonthDay and
ToTemporalZonedDateTime. Object conversion and ISO parsing are
continuations. In particular, numeric arguments never reach either,
even if their decimal representation could be parsed as an ISO string.
The two optional time routes choose different defaults for undefined.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.Like
open Values (Text Number)

inductive Target where
  | date | dateTime | time | yearMonth | monthDay | zonedDateTime
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Route where
  | required (target : Target)
  | midnight | startOfDay
  deriving DecidableEq, Repr, Lean.ToExpr

def Route.target : Route → Target
  | .required t => t
  | .midnight | .startOfDay => .time

inductive Input where
  | object (target : Target) (id : ObjectId)
  | parse (target : Target) (text : Text)
  | midnight | startOfDay
  deriving Repr, Lean.ToExpr

def split (route : Route) : Value → Completion Input
  | .object i => .normal (.object route.target i)
  | .primitive (.text x) => .normal (.parse route.target x)
  | .primitive .undef =>
    match route with
    | .required _ => .typeError
    | .midnight => .normal .midnight
    | .startOfDay => .normal .startOfDay
  | _ => .typeError

def passes (route : Route) : Value → Bool
  | .object _ | .primitive (.text _) => true
  | .primitive .undef =>
    match route with
    | .required _ => false
    | _ => true
  | _ => false

def enter {S A : Type} (route : Route) (v : Value) (h : Heap S)
    (k : Input → Heap S → Option (Outcome S A)) : Option (Outcome S A) :=
  match split route v with
  | .normal x => k x h
  | .typeError => some (.typeError,h)
  | .throwValue e => some (.throwValue e,h)

def Rejected {S : Type} (route : Route) (v : Value) (h : Heap S) :=
  ∀ (A : Type) (k : Input → Heap S → Option (Outcome S A)), enter route v h k = some (.typeError,h)

theorem rejects_iff (r : Route) (v : Value) : split r v = .typeError ↔ passes r v = false := by
  cases r <;> cases v <;> (try rename_i d; cases d <;> skip) <;>
    constructor <;> intro h <;> first | rfl | cases h

theorem rejected_iff {S : Type} (r : Route) (v : Value) (h : Heap S) :
    Rejected r v h ↔ passes r v = false := by
  rw [← rejects_iff]
  constructor
  · intro stop
    have never := stop Unit (fun _ _ => none)
    unfold enter at never
    split at never <;> first | assumption | cases never
  · intro err A k
    rw [enter,err]

theorem number {S : Type} (r : Route) (x : Number) (h : Heap S) :
    Rejected r (.primitive (.number x)) h := fun _ _ => rfl

theorem optional_time :
    split .midnight .undef = .normal .midnight ∧
    split .startOfDay .undef = .normal .startOfDay ∧
    split (.required .time) .undef = .typeError :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Objects.Temporal.Like
