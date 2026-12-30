import ObjectIntlDateStyleReturn
import ObjectIntlDateStyleSchedule

/-!
ECMA-402 §§11.1.2 and 11.3.2. dateStyle/timeStyle are copied from independent internal slots. In the other cases only the selected best-fit pattern is queried. Match compatibility is made an explicit hypothesis, quantified separately from option conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open DateConflict (Input)

structure Components where
  period : Option Input := none
  digits : Option Input := none
  zone : Option Input := none
  deriving Repr, Lean.ToExpr, DecidableEq

structure Request where
  dateDefaults : Bool
  explicit : Components
  deriving Repr, Lean.ToExpr, DecidableEq

-- year, month, day receive "numeric" only in the default date branch.
def request (k : Field) (v : Option Input) : Request :=
  match k with
  | .period => ⟨v.isNone,{period:=v}⟩
  | .digits => ⟨v.isNone,{digits:=v}⟩
  | .zone => ⟨true,{zone:=v}⟩
  | _ => ⟨true,{}⟩

abbrev BestFit := Request → Components

def selectedSlot (model : BestFit) (k : Field) (v : Option Input) :=
  match k with
  | .date | .time => v
  | .period => (model (request k v)).period
  | .digits => (model (request k v)).digits
  | .zone => (model (request k v)).zone

def Supports (model : BestFit) (k : Field) (e : Option Input) : Prop :=
  match k with
  | .date | .time => True
  | .period => (model (request k e)).period = e
  | .digits => (model (request k e)).digits = e
  | .zone => (model (request k e)).zone = e

theorem direct {k : Field} (ok : k.direct = true) (model e) : Supports model k e := by
  cases k <;> first | exact True.intro | cases ok

theorem selectedSlot_eq {model k e} (yes : Supports model k e) :
    selectedSlot model k e = e := by
  cases k <;> first | rfl | exact yes

-- A concrete policy witness prevents a vacuous implication. No best-fit
-- behavior for any real engine is inferred from this existence statement.
def retain (q : Request) := q.explicit
theorem witness (k e) : Supports retain k e := by
  cases k <;> first | exact True.intro | rfl

theorem no_promised_period {model : BestFit} {e : Input}
    (omitted : (model (request .period (some e))).period = none) :
    selectedSlot model .period (some e) ≠ some e := by
  intro same
  have wrong := omitted.symm.trans same
  cases wrong

structure Checked (k : Field) (x : Row) : Prop where
  option : Processed k x.arg x.observed
  resolve : ∀ model, Supports model k x.observed →
    selectedSlot model k x.observed = x.observed ∧
      Returns k ((selectedSlot model k x.observed).map Input.value)
  directSlot : k.direct = true → ∀ model,
    selectedSlot model k x.observed = x.observed ∧ Returns k (x.observed.map Input.value)

theorem checked {k x} (ok : reading k (Row.arg x) x.observed = true) : Checked k x :=
  ⟨processed ok,fun _ survives => ⟨selectedSlot_eq survives,returns _ _⟩,
    fun h model => ⟨selectedSlot_eq (direct h model _),returns _ _⟩⟩

end JsProof.Objects.Intl.DateStyle
