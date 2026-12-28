import Test262CompoundNumbers
import Test262Assert

/-!
ES2025 number and Boolean expressions. Abstract equality on these two primitive types can use numeric equality, whereas strict equality preserves the tag. Number arithmetic uses the shared exact binary64 operations. The bitwise result has 32 bits after ToInt32 conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ExpressionEval
open Values (Number Datum)
open Compound.ArithmeticNumber (run bitwise bits encode unsigned signed)
open GeneratorMeta (unpack repack)

inductive Prim where
  | number (n : Number)
  | flag (b : Bool)
  deriving DecidableEq

def Prim.datum : Prim → Datum
  | .number n => .number n
  | .flag b => .flag b

def Prim.numeric : Prim → Number
  | .number n => n
  | .flag b => .ofNat (if b then 1 else 0)

inductive Op where
  | multiply | add | greater | loose | strict | bitOr
  deriving DecidableEq, Lean.ToExpr

def applyOp (op : Op) (a b : Prim) : Option Prim :=
  match op with
  | .multiply => (run a.numeric b.numeric .mul).map Prim.number
  | .add => (run a.numeric b.numeric .add).map Prim.number
  | .greater => some (.flag (a.numeric.gt b.numeric))
  | .loose => some (.flag (a.numeric.strictEqual b.numeric))
  | .strict => some (.flag (Harness.strict a.datum b.datum))
  | .bitOr => (run a.numeric b.numeric .bor).map Prim.number

theorem strict_distinct (x b) :
    applyOp .strict (.number x) (.flag b) = some (.flag false) := rfl

theorem expanded_or (a b) : applyOp .bitOr a b =
    some (.number (.ofInt (signed (encode
      ((bits 32 (unsigned a.numeric)).zipWith (· || ·) (bits 32 (unsigned b.numeric))))))) := by
  rw [applyOp,run,Compound.ArithmeticNumber.bitwise_bits]
  rfl

inductive Expr where
  | literal (value : Nat)
  | variableX
  | negate (e : Expr)
  | binary (op : Op) (left right : Expr)
  deriving Lean.ToExpr

def eval (x : Option Number) : Expr → Option Prim
  | .literal n => some (.number (.ofNat n))
  | .variableX => x.map Prim.number
  | .negate e => do pure (.number (← eval x e).numeric.negate)
  | .binary op a b => do
    let u ← eval x a
    let v ← eval x b
    applyOp op u v

inductive Evaluates (x : Option Number) : Expr → Prim → Prop where
  | literal : Evaluates x (.literal n) (.number (.ofNat n))
  | variableX : x = some n → Evaluates x .variableX (.number n)
  | negate : Evaluates x e v → Evaluates x (.negate e) (.number v.numeric.negate)
  | binary : Evaluates x a u → Evaluates x b v → applyOp op u v = some w →
      Evaluates x (.binary op a b) w

theorem eval_iff {x e v} : eval x e = some v ↔ Evaluates x e v := by
  constructor
  · intro ok
    induction e generalizing v with
    | literal => cases ok;exact .literal
    | variableX =>
      cases x with
      | none => cases ok
      | some => cases ok;exact .variableX rfl
    | negate e ih =>
      obtain ⟨_,h,ok⟩ := unpack ok
      cases ok
      exact .negate (ih h)
    | binary op a b left right =>
      obtain ⟨_,l,ok⟩ := unpack ok
      obtain ⟨_,r,ok⟩ := unpack ok
      exact .binary (left l) (right r) ok
  · intro ok
    induction ok with
    | literal => rfl
    | variableX h => cases h;rfl
    | negate _ ih => exact repack ih rfl
    | binary _ _ out left right => exact repack left (repack right out)

theorem Evaluates.unique {x e a b} (ha : Evaluates x e a) (hb : Evaluates x e b) : a = b :=
  Option.some.inj ((eval_iff.mpr ha).symm.trans (eval_iff.mpr hb))

theorem independent {e v} (closed : Evaluates none e v) (x) : Evaluates x e v := by
  induction closed with
  | literal => exact .literal
  | variableX h => cases h
  | negate _ ih => exact .negate ih
  | binary _ _ apply left right => exact .binary left right apply

end JsProof.Test262.ExpressionEval
