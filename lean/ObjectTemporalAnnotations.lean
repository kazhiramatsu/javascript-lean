import ObjectTemporal
import TextValue

/-!
Temporal §§13.31–13.35. Necessary conditions for the ISO parse goals.
The time-zone annotation, if present, precedes all key/value annotations.
An unknown non-critical key is ignored. Remember whether the *first*
calendar was critical, even across ignored annotations.

The scanner deliberately leaves time-zone name and annotation value
validation to later steps. Passing this stage never proves a successful
parse. A failure already suffices for a RangeError.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

inductive Fault where
  | character | negativeYearZero | fraction | brackets | key | zoneOrder
  | criticalUnknown | criticalDuplicate | utcDesignator | dateSuffix | missingBody
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Note where
  | zone
  | tagged (critical : Bool) (key : Text)
  deriving Repr, Lean.ToExpr

def lower (u : Nat) : Bool := decide (97 ≤ u ∧ u ≤ 122)
def decimal (u : Nat) : Bool := decide (48 ≤ u ∧ u ≤ 57)
def start (u : Nat) : Bool := lower u || u == 95
def part (u : Nat) : Bool := start u || decimal u || u == 45

def keyOK : Text → Bool
  | [] => false
  | x::xs => start x && xs.all part

def calendarKey : Text := [117,45,99,97]

/-- The scanner drops annotation values only after classifying the key. -/
def note (body : Text) : Note :=
  let (critical,content) := match body with
    | 33::rest => (true,rest)
    | _ => (false,body)
  if content.contains 61 then .tagged critical (content.takeWhile (· != 61))
  else .zone

structure State where
  started : Bool := false
  calendar : Option Bool := none
  deriving Repr, Lean.ToExpr

def step (s : State) : Note → Except Fault State
  | .zone => if s.started then .error .zoneOrder else .ok {s with started := true}
  | .tagged flag k =>
    if !keyOK k then .error .key
    else if k = calendarKey then
      match s.calendar with
      | none => .ok ⟨true,some flag⟩
      | some was => if flag || was then .error .criticalDuplicate else .ok ⟨true,some false⟩
    else if flag then .error .criticalUnknown
    else .ok {s with started := true}

/-- Independent rules for continuing to the next annotation. -/
inductive Continues : State → Note → State → Prop where
  | zone : Continues {} .zone ⟨true,none⟩
  | first (b flag) : Continues ⟨b,none⟩ (.tagged flag calendarKey) ⟨true,some flag⟩
  | repeated : Continues ⟨true,some false⟩ (.tagged false calendarKey) ⟨true,some false⟩
  | ignored (s : State) {k} : keyOK k = true → k ≠ calendarKey →
      Continues s (.tagged false k) {s with started := true}

theorem advances {s n t} (h : Continues s n t) : step s n = .ok t := by
  cases h with
  | zone => rfl
  | first b flag => rfl
  | repeated => rfl
  | ignored s ok ne => simp only [step,ok,ne,Bool.not_true,ite_false,Bool.false_eq_true]

def walk (s : State) : List Note → Except Fault State
  | [] => .ok s
  | x::xs => match step s x with
    | .ok mid => walk mid xs
    | .error e => .error e

inductive Accepted : State → List Note → State → Prop where
  | done (s) : Accepted s [] s
  | more {s n mid ns t} : Continues s n mid → Accepted mid ns t → Accepted s (n::ns) t

theorem walks {s ns t} (h : Accepted s ns t) : walk s ns = .ok t := by
  induction h with
  | done => rfl
  | more first _ ih => rw [walk,advances first]; exact ih

theorem stops {s ns t e} (bad : walk s ns = .error e) : ¬ Accepted s ns t := by
  intro h
  rw [walks h] at bad
  cases bad

theorem duplicate {old next : Bool} (critical : next || old = true) :
    step ⟨true,some old⟩ (.tagged next calendarKey) = .error .criticalDuplicate := by
  cases old <;> cases next <;> first | rfl | cases critical

theorem later_zone (seen : Option Bool) :
    step ⟨true,seen⟩ .zone = .error .zoneOrder := rfl

theorem unknown {k : Text} (s : State) (ok : keyOK k = true) (ne : k ≠ calendarKey) :
    step s (.tagged true k) = .error .criticalUnknown := by
  simp only [step,ok,ne,Bool.not_true,ite_false,Bool.false_eq_true,ite_true]

end JsProof.Objects.Temporal.ISO
