import Test262MathExactCompute
import Test262NumberRangeTerms

/-! Primitive operands, pure argument evaluation and argument selection.
Only actual parameters used by the intrinsic undergo ToNumber. Additional
actuals must still produce a normal result. No object hooks are assumed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.MathExact
open Values
open Compound.ArithmeticNumber (product sum quotient)

abbrev Env := List (String × Datum)

inductive Atom where
  | plain (d : Datum)
  | decimal (n places : Nat)
  | predefined (k : NumberSurface.Constant)
  | read (name : String)
  deriving Repr, Lean.ToExpr

def Atom.value (env : Env) : Atom → Option Datum
  | .plain d => some d
  | .decimal n places => (Decimal.ofParts false n (-(places : Int))).map Datum.number
  | .predefined k => some (.number k.value)
  | .read name => env.lookup name

inductive Arithmetic where
  | multiply | divide | add | subtract
  deriving Repr, Lean.ToExpr

mutual
  inductive Term where
    | atom (a : Atom)
    | signed (neg : Bool) (operand : Term)
    | binary (op : Arithmetic) (a b : Term)
    | call (m : Method) (xs : Arguments)
    deriving Repr, Lean.ToExpr

  inductive Arguments where
    | nil
    | more (operand : Term) (tail : Arguments)
    deriving Repr, Lean.ToExpr
end

def toNumber : Datum → Option Number
  | .number n => some n
  | .text s => NumericText.toNumber s
  | .undef => some .nan
  | .null => some .posZero
  | .flag b => some (.ofNat (if b then 1 else 0))
  | .big _ => none

def arithmetic (op : Arithmetic) (a b : Datum) : Option Number := do
  let .number x := a | none
  let .number y := b | none
  match op with
  | .multiply => product x y
  | .divide => quotient x y
  | .add => sum x y
  | .subtract => sum x y.negate

def Method.used (xs : List Datum) : Method → List Datum
  | .extreme _ | .hypot => xs
  | .atan2 | .imul => xs.take 2
  | _ => xs.take 1

def convert : List Datum → Option (List Number)
  | [] => some []
  | d::ds => do
    let x ← toNumber d
    return x :: (← convert ds)

mutual
  def eval (ρ : Env) : Term → Option Datum
    | .atom a => a.value ρ
    | .signed neg t => do
      let n ← toNumber (← eval ρ t)
      return .number (if neg then n.negate else n)
    | .binary op a b => do
      let x ← eval ρ a
      let y ← eval ρ b
      return .number (← arithmetic op x y)
    | .call m xs => do
      let vs ← values ρ xs
      let ns ← convert (m.used vs)
      return .number (← compute ns m)

  def values (ρ : Env) : Arguments → Option (List Datum)
    | .nil => some []
    | .more t ts => do
      let v ← eval ρ t
      return v :: (← values ρ ts)
end

end JsProof.Test262.MathExact
