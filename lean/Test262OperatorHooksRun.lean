import Test262OperatorHooksLaws

/-!
ECMA-262 2025 §§13.5 and 13.8. Logical negation uses ToBoolean directly. The shift count and the signed or unsigned left operand use the shared arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorHooks
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V key fn hidden num str)
open Assignments (ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish textToken numberToken booleanToken)

open Compound.ArithmeticNumber (signed unsigned)
open Objects.Compound (Binary chain Converted Calculated)

inductive Unary where
  | plus | minus | complement
  deriving Repr, Lean.ToExpr

def Unary.apply (n : Number) : Unary → Number
  | .plus => n
  | .minus => n.negate
  | .complement => .ofInt (-(signed (unsigned n)) - 1)

inductive Mode where
  | logical
  | unary (u : Unary)
  | shift (named unsignedShift objectFirst : Bool) (other : Number)
  deriving Repr, Lean.ToExpr

def Mode.bound : Mode → Bool
  | .shift named .. => named
  | _ => true

def op (u : Bool) : Binary := if u then .ushr else .shr
def number (n : Number) : V := .primitive (.number n)
def lhs (v : V) (first : Bool) (n : Number) : V := if first then v else number n
def rhs (v : V) (first : Bool) (n : Number) : V := if first then number n else v

def operand (named : Bool) (h : Store) : Option Answer :=
  if named then readObject h else some (.normal (.object 2),h)

theorem operand_read (named o prev) :
    operand named (heap o named prev) = some (.normal (.object 2),heap o named prev) := by
  cases named <;> rfl

def negation (v : V) (h : Store) : Option Answer :=
  some (.normal (.primitive (.flag (!Properties.truthy v))),h)

def Unary.operation (u : Unary) (v : V) (h : Store) : Option Answer :=
  match v with
  | .primitive (.number n) => some (.normal (number (u.apply n)),h)
  | _ => none

/-- Non-additive conversion shares ToNumeric with subtraction.
All admitted primitive method results are Number values. -/
def convert (o : Literal) (v : V) (h : Store) :=
  Objects.Compound.convert (arithmetic o) .sub h v

def run (o : Literal) (h : Store) : Mode → Option Answer
  | .logical => chain (readObject h) negation
  | .unary u => chain (readObject h) fun v t => chain (convert o v t) u.operation
  | .shift named us first n => chain (operand named h) fun v t =>
    Objects.Compound.calculate (arithmetic o) (op us) t (lhs v first n) (rhs v first n)

inductive Applied (o : Literal) (h : Store) : Mode → Answer → Prop where
  | logical : Get deny h 9 (key "object") (.object 9) h.nodes.length (.normal (.object 2),h) →
      Applied o h .logical (.normal (.primitive (.flag false)),h)
  | unary : Get deny h 9 (key "object") (.object 9) h.nodes.length (.normal (.object 2),h) →
      Converted (arithmetic o) .sub h (.object 2) arg →
      arg.bind u.operation = some out → Applied o h (.unary u) out
  | shift : (named = true → Get deny h 9 (key "object") (.object 9) h.nodes.length (.normal (.object 2),h)) →
      Calculated (arithmetic o) (op us) h (lhs (.object 2) first n) (rhs (.object 2) first n) out →
      Applied o h (.shift named us first n) out

def evaluate (o : Literal) (m : Mode) (prev : Trace) :=
  run o (heap o m.bound prev) m

theorem shift_read (o named us first n prev) :
    evaluate o (.shift named us first n) prev =
    Objects.Compound.calculate (arithmetic o) (op us) (heap o named prev)
      (lhs (.object 2) first n) (rhs (.object 2) first n) := by
  cases named <;> rfl

theorem numeric (o prev) :
    Converted (arithmetic o) .sub (heap o true prev) (.object 2)
      (project o (heap o true prev)) := by
  apply Objects.Compound.convert_iff.mp
  unfold Objects.Compound.convert
  change chain (Conversion.Exotic.run (ops o) Symbols.Constant.toPrimitive.id
    (heap o true prev) (some .number) (.object 2)) _ = _
  rw [projection]
  cases o with
  | direct p _ => cases p <;> rfl
  | both r | fallback r =>
    cases r with
    | atom p => cases p <;> rfl
    | fresh => rfl

theorem unary_iff {o u prev out} :
    evaluate o (.unary u) prev = some out ↔
      (project o (heap o true prev)).bind u.operation = some out := by
  change chain (Objects.Compound.convert (arithmetic o) .sub (heap o true prev)
    (.object 2)) u.operation = some out ↔ _
  rw [Objects.Compound.convert_iff.mpr (numeric o prev)]
  exact Iff.rfl

theorem evaluate_iff {o m prev out} :
    evaluate o m prev = some out ↔ Applied o (heap o m.bound prev) m out := by
  constructor
  · intro eq
    cases m with
    | logical =>
      change some ((.normal (.primitive (.flag false)),heap o true prev) : Answer) = some out at eq
      cases eq
      exact .logical (global_read o prev)
    | unary u => exact .unary (global_read o prev) (numeric o prev) (unary_iff.mp eq)
    | shift named us first n =>
      rw [shift_read] at eq
      exact .shift (by intro yes; cases yes; exact global_read o prev) (Objects.Compound.calculate_iff.mp eq)
  · intro pr
    cases pr with
    | logical => rfl
    | unary _ result eq =>
      have same := (Objects.Compound.convert_iff.mpr result).symm.trans
        (Objects.Compound.convert_iff.mpr (numeric o prev))
      cases Option.some.inj same
      exact unary_iff.mpr eq
    | shift _ p => rw [shift_read]; exact Objects.Compound.calculate_iff.mpr p

theorem logical (o prev) :
    evaluate o .logical prev = some (.normal (.primitive (.flag false)),heap o true prev) := rfl

end JsProof.Test262.OperatorHooks
