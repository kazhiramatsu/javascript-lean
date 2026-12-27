import Test262StringExoticObject
import Test262StringState
import Test262IntrinsicNames
import Test262CompoundNumbers
import ObjectCompoundPower

/-! Primitive keys go through ToString. The host premise for a power
expression applies only at that expression's operands. A quoted "-0"
stays a non-index name whereas numeric negative zero becomes "0". -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringExotic
open Values Objects
open Objects.Compound.Power (Engine ExactAt)
open BoxedBrand (State World Receiver freshId)

inductive Subscript where
  | literal (d : Datum)
  | powerMinus (base exponent delta : Nat)
  deriving Repr, Lean.ToExpr

def Subscript.assumes (f : Engine) : Subscript → Prop
  | .literal _ => True
  | .powerMinus x n _ => ExactAt f x n

def Subscript.evaluate (f : Engine) : Subscript → Option Datum
  | .literal d => some d
  | .powerMinus x n d => do
    let pow := f (.ofNat x) (.ofNat n)
    return .number (← JsProof.Test262.Compound.ArithmeticNumber.sum pow (Number.ofNat d).negate)

def Subscript.target : Subscript → Option Datum
  | .literal d => some d
  | .powerMinus x n d => do
    let pow := Number.ofNat (x^n)
    return .number (← JsProof.Test262.Compound.ArithmeticNumber.sum pow (Number.ofNat d).negate)

theorem Subscript.exact {f : Engine} {q : Subscript} (ok : q.assumes f) :
    q.evaluate f = q.target := by
  cases q with
  | literal => rfl
  | powerMinus x n d =>
    change f (.ofNat x) (.ofNat n) = Number.ofNat (x^n) at ok
    rw [evaluate,target,ok]

def available (s : Text) := decide (Key.string s = Assign.lengthKey) || DescriptorScripts.freshField s

def convert (d : Datum) : Option Text := do
  let .normal s ← StringScripts.codec.asText (.primitive d) | none
  if available s then some s else none

def Subscript.key (q : Subscript) := q.target.bind convert

def Resolves (q : Subscript) (name : Text) : Prop :=
  available name = true ∧ ∃ d, q.target = some d ∧
    StringScripts.codec.asText (.primitive d) = some (.normal name) ∧
    ∀ f, q.assumes f → q.evaluate f = some d

theorem resolves {q : Subscript} {name} (ok : q.key = some name) : Resolves q name := by
  rw [Subscript.key] at ok
  cases t : q.target with
  | none => rw [t] at ok; cases ok
  | some d =>
    rw [t] at ok
    change convert d = some name at ok
    rw [convert] at ok
    cases c : StringScripts.codec.asText (.primitive d) with
    | none => rw [c] at ok; cases ok
    | some r =>
      rw [c] at ok
      cases r with
      | typeError | throwValue => cases ok
      | normal s =>
        change (if available s then some s else none) = some name at ok
        split at ok
        next valid =>
          cases ok
          exact ⟨valid,d,t,c,fun f eq => (Subscript.exact eq).trans t⟩
        next => cases ok

def read (h : World) (k : Key) : Option Objects.Value :=
  match search h freshId k 3 with
  | some none => some .undef
  | some (some ⟨_,.data v ..⟩) => some v
  | _ => none

theorem reads {h k v} (ok : read h k = some v) (call : Calls State) (this : Objects.Value) :
    Get call h freshId k this 3 (.normal v,h) := by
  rw [read] at ok
  cases step : search h freshId k 3 with
  | none => rw [step] at ok;cases ok
  | some hit =>
    rw [step] at ok
    cases hit with
    | none => cases ok; exact ⟨_,search_iff.mpr step,.absent⟩
    | some pair =>
      obtain ⟨id,desc⟩ := pair
      cases desc with
      | data => cases ok; exact ⟨_,search_iff.mpr step,.data⟩
      | accessor => cases ok

end JsProof.Test262.StringExotic
