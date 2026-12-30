import ObjectIntlConstruction
import ObjectIntlOptions

/-!
The tested surface consists of Number and BigInt inputs, Date method calls and one Collator invocation. This layer separates the constructor selected by the built-in from the visible namespace property. String.prototype.localeCompare uses the default locale, even when a distinct guard used an explicit English Collator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Intrinsic
open Options (ascii)
open Values (Text)

inductive Route where
  | big | number | date | text
  deriving Lean.ToExpr,Repr,DecidableEq

def Route.service : Route → Service
  | .big | .number => .number
  | .date => .dateTime
  | .text => .collator

def Route.key : Route → String
  | .big => "useGrouping"
  | .number => "maximumFractionDigits"
  | .date => "year"
  | .text => "sensitivity"

def string (s : String) := Value.primitive (.text (ascii s))

def Route.injected : Route → Value
  | .big => .primitive (.flag false)
  | .number => .primitive (.number (.ofNat 1))
  | .date => string "2-digit"
  | .text => string "base"

def Route.request (k : Route) (mutatePrototype : Bool) : List Text :=
  if mutatePrototype then match k with
    | .big => [ascii "en-US"]
    | .number | .date => [ascii "en"]
    | .text => []
  else []

def Route.locales (k : Route) (mutatePrototype : Bool) : Value :=
  match k.request mutatePrototype with
  | [] => .undef
  | x::_ => .primitive (.text x)

def Route.guarded (k : Route) := k != .big

theorem optional (k : Route) : k.service ≠ .display := by cases k <;> intro h <;> cases h

theorem independent : Route.text.request true = [] ∧ Route.text.guarded = true := ⟨rfl,rfl⟩

end JsProof.Objects.Intl.Intrinsic
