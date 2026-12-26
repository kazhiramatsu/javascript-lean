import Test262Source
import Test262Lex
import Test262Decimal

/-! A small closed Script grammar for unmodified Test262 input. No declarations
or writes, no user callbacks, no dynamic property lookup and no ASI. Defaults
for missing arguments are the ECMAScript value undefined. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Positive
open Values

inductive Predicate where
  | isNaN | isFinite | isInteger | isSafeInteger
  deriving Lean.ToExpr

inductive Expr where
  | literal (x : Literal)
  | binary64 (x : Number)
  | number (method : Predicate) (x : Expr)
  | objectIs (x y : Expr)
  | boolean (x : Expr)
  | not (x : Expr)
  | discard (x : Expr)
  deriving Lean.ToExpr

structure Statement where
  relation : Option Bool
  actual : Expr
  expected : Expr
  message : Option Text
  deriving Lean.ToExpr

deriving instance DecidableEq for Literal, Predicate, Expr, Statement

private abbrev Input := List Lex.Kind
private abbrev Parser := Input → Option (Expr × Input)

private def signed (neg : Bool) : Parser
  | .decimal n :: tail => do
    -- Stay below the implementation latitude of RoundMVResult.
    guard (n < 10^20)
    return (.literal (.number neg n), tail)
  | .fraction c e :: tail => do
    let x ← Decimal.ofParts neg c e
    return (.binary64 x, tail)
  | .bigint n :: tail => do
    guard neg
    return (.literal (.big (-n)), tail)
  | .word "NaN" :: tail => some (.literal .nan, tail)
  | .word "Infinity" :: tail => some (.literal (.infinity neg), tail)
  | _ => none

theorem fraction_iff (neg : Bool) (c : Nat) (e : Int) (x : Number) (ts : List Lex.Kind) :
    signed neg (.fraction c e :: ts) = some (.binary64 x, ts) ↔
    c < 10^20 ∧ e.natAbs ≤ 4096 ∧
      Decimal.Rounded neg (Decimal.parts c e).1 (Decimal.parts c e).2 x := by
  rw [← Decimal.ofParts_iff, signed]
  cases Decimal.ofParts neg c e <;> simp

private def predicate : String → Option Predicate
  | "isNaN" => some .isNaN
  | "isFinite" => some .isFinite
  | "isInteger" => some .isInteger
  | "isSafeInteger" => some .isSafeInteger
  | _ => none

private def arg (parse : Parser) : Parser
  | .rp :: tail => some (.literal .undef, tail)
  | ts => do
    let (x, .rp :: tail) ← parse ts | none
    return (x, tail)

private def objectIs (parse : Parser) : Parser
  | .rp :: tail => some (.objectIs (.literal .undef) (.literal .undef), tail)
  | ts => do
    let (x, rest) ← parse ts
    match rest with
    | .rp :: tail => return (.objectIs x (.literal .undef), tail)
    | .comma :: more =>
      let (y, .rp :: tail) ← parse more | none
      return (.objectIs x y, tail)
    | _ => none

private def unary (op : Expr → Expr) (parse : Parser) (ts : Input) : Option (Expr × Input) := do
  let (x, rest) ← parse ts
  return (op x, rest)

private def expression : Nat → Parser
  | 0, _ => none
  | n+1, ts => match ts with
    | .word "Number" :: .dot :: .word "POSITIVE_INFINITY" :: tail =>
      some (.literal (.infinity false), tail)
    | .word "Number" :: .dot :: .word "NEGATIVE_INFINITY" :: tail =>
      some (.literal (.infinity true), tail)
    | .word "Number" :: .dot :: .word "MAX_VALUE" :: tail =>
      some (.binary64 Decimal.maxValue, tail)
    | .word "Number" :: .dot :: .word "NaN" :: tail => some (.literal .nan, tail)
    | .word "Number" :: .dot :: .word name :: .lp :: rest => do
      let f ← predicate name
      unary (.number f) (arg (expression n)) rest
    | .word "Boolean" :: .lp :: rest => unary .boolean (arg (expression n)) rest
    | .word "Object" :: .dot :: .word "is" :: .lp :: rest => objectIs (expression n) rest
    | .word "void" :: rest => unary .discard (expression n) rest
    | .bang :: rest => unary .not (expression n) rest
    | .lp :: rest => do
      let (x, .rp :: tail) ← expression n rest | none
      return (x, tail)
    | .word "true" :: tail => some (.literal (.flag true), tail)
    | .word "false" :: tail => some (.literal (.flag false), tail)
    | .word "undefined" :: tail => some (.literal .undef, tail)
    | .word "null" :: tail => some (.literal .null, tail)
    | .text s :: tail => some (.literal (.text s), tail)
    | .bigint z :: tail => some (.literal (.big z), tail)
    | .sign neg :: rest => signed neg rest
    | _ => signed false ts

private def endCall (rel : Option Bool) (x y : Expr) : Input → Option (Statement × Input)
  | .rp :: .semi :: rest => some (⟨rel,x,y,none⟩, rest)
  | .comma :: .text s :: .rp :: .semi :: rest => some (⟨rel,x,y,some s⟩, rest)
  | _ => none

private def statement : Input → Option (Statement × Input)
  | .word "assert" :: .lp :: rest => do
    let (x, tail) ← expression rest.length rest
    endCall none x (.literal .undef) tail
  | .word "assert" :: .dot :: .word name :: .lp :: rest => do
    let rel ← match name with
      | "sameValue" => some true
      | "notSameValue" => some false
      | _ => none
    let (x, .comma :: more) ← expression rest.length rest | none
    let (y, tail) ← expression more.length more
    endCall (some rel) x y tail
  | _ => none

private def statements : Nat → Input → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    let (s, rest) ← statement ts
    return s :: (← statements n rest)

def parse (ts : Lex.Tokens) : Option (List Statement) := do
  guard (!ts.isEmpty)
  statements ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.Positive
