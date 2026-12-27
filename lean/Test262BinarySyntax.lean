import Test262BinaryLex
import Test262BinaryArithmetic
import Test262ObjectBoxTerms

/-!
The ordinary infix fragment keeps writes, boxing, direct eval and the
short-circuit operators explicit. Primitive literals retain Number vs
BigInt tags. The parser validates every token, including the unused
messages on Test262Error branches.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

open JsProof.Test262.Runtime (Lexeme)

inductive Unary where
  | positive | negative | not | complement | discard | typeOf
  deriving Repr, Lean.ToExpr

inductive Builtin where
  | object | number | string | boolean | symbol | isNaN | numberIsNaN
  deriving Repr, Lean.ToExpr

inductive Operator where
  | numeric (op : Binary)
  | order (op : Relational.Op)
  | equal (strict invert : Bool)
  | and | or | sequence | set
  deriving Repr, Lean.ToExpr

inductive FieldValue where
  | constant (v : V)
  | emptyObject
  | method (c : Closure)
  | variableRef (name : String)
  deriving Repr, Lean.ToExpr

abbrev Fields := List (Key × FieldValue)

inductive Expr where
  | literal (v : V)
  | name (x : String)
  | property (x field : String)
  | closure (body : Closure)
  | object (fields : Fields)
  | call (name : String)
  | immediate (trace : String × Text) (field : Key) (c : Closure)
  | immediateThrow (trace : String × Text) (result : Delivery)
  | group (term : Expr)
  | unary (op : Unary) (term : Expr)
  | binary (op : Operator) (left right : Expr)
  | invoke (ctor : Bool) (method : Builtin) (arg : Option Expr)
  | direct (body : Expr)
  | stringify (receiver : Expr)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | hoisted (x : String) (c : Closure)
  | declare (x : String) (init : Option Expr)
  | evaluate (expr : Expr)
  | rejectIf (condition message : Expr)
  | same (positive : Bool) (a b : Expr)
  | check (expr : Expr)
  | raisesUser (ctor : String) (expr : Expr)
  | raises (kind : Fault) (expr : Expr)
  | tolerated (kind : Fault) (expr alternate : Expr) (binder : String)
  | caught (kind : Fault) (expr message alternate : Expr) (binder : String)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def Statement.assertion : Statement → Bool
  | .hoisted .. | .declare .. | .evaluate .. => false
  | _ => true

def Operator.power : Operator → Nat
  | .sequence => 1
  | .set => 2
  | .or => 3
  | .and => 4
  | .numeric .bor => 5
  | .numeric .bxor => 6
  | .numeric .band => 7
  | .equal .. => 8
  | .order _ => 9
  | .numeric .shl | .numeric .shr | .numeric .ushr => 10
  | .numeric .add | .numeric .sub => 11
  | .numeric .mul | .numeric .div | .numeric .mod => 12
  | .numeric .exp => 13

def Operator.right : Operator → Nat
  | .set => 2
  | .numeric .exp => 13
  | op => op.power+1

def Operator.build (op : Operator) (a b : Expr) : Option Expr := do
  match op,a with
  | .set,.name _ | .set,.property .. => pure ()
  | .set,_ | .numeric .exp,.unary .. => none
  | _,_ => pure ()
  return .binary op a b

theorem no_bare_negated_base (op : Unary) (a b : Expr) :
    Operator.build (.numeric .exp) (.unary op a) b = none := rfl

namespace Read

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def binary : Lexeme → Option Operator
  | .eq => some .set
  | .comma => some .sequence
  | .both => some .and
  | .word "||" => some .or
  | .same => some (.equal true false)
  | .word "!==" => some (.equal true true)
  | .word "==" => some (.equal false false)
  | .word "!=" => some (.equal false true)
  | .word "<" => some (.order .lt)
  | .word ">" => some (.order .gt)
  | .word "<=" => some (.order .le)
  | .word ">=" => some (.order .ge)
  | .star => some (.numeric .mul)
  | .plus => some (.numeric .add)
  | .minus => some (.numeric .sub)
  | .word "/" => some (.numeric .div)
  | .word "%" => some (.numeric .mod)
  | .word "**" => some (.numeric .exp)
  | .word "|" => some (.numeric .bor)
  | .word "&" => some (.numeric .band)
  | .word "^" => some (.numeric .bxor)
  | .word "<<" => some (.numeric .shl)
  | .word ">>" => some (.numeric .shr)
  | .word ">>>" => some (.numeric .ushr)
  | _ => none

def unary : Lexeme → Option Unary
  | .bang => some .not
  | .plus => some .positive
  | .minus => some .negative
  | .word "void" => some .discard
  | .word "typeof" => some .typeOf
  | .word "~" => some .complement
  | _ => none

def builtin : String → Option Builtin
  | "Number" => some .number
  | "Boolean" => some .boolean
  | "String" => some .string
  | "Object" => some .object
  | "Symbol" => some .symbol
  | "isNaN" => some .isNaN
  | _ => none

def constant (name : String) : Option Number :=
  match name with
  | "MAX_SAFE_INTEGER" => some (.ofNat (2^53-1))
  | "MIN_SAFE_INTEGER" => some (.ofInt (1-2^53))
  | "EPSILON" => some (.ofBits 0x3cb0000000000000)
  | _ => ObjectBox.Read.constant name

-- The suffix n is consumed separately. Signs belong to unary operators.
def magnitude (n : NumericText.Digits) (ds : Text) : Option Int :=
  if n.rest.isEmpty && !ds.isEmpty then some n.value else none

def big (raw : Text) : Option Int :=
  match Numeral.shape raw with
  | none => none
  | some a =>
    if a.legacy then none else
    match Numeral.strip a.base false a.digits with
    | none => none
    | some ds => magnitude (NumericText.scan a.base 0 0 ds) ds

def word (strict : Bool) (name : String) : Option Expr := do
  match name with
  | "true" => return .literal (flag true)
  | "false" => return .literal (flag false)
  | "null" => return .literal (.primitive .null)
  | "undefined" => return .literal .undef
  | "NaN" => return .literal (.primitive (.number .nan))
  | "Infinity" => return .literal (.primitive (.number .posInfinity))
  | _ =>
    let c :: cs := bytes name | none
    if Numeral.Scanner.start c cs then
      let raw := (c :: cs).map Char.toNat
      if let 110 :: rev := raw.reverse then
        return .literal (.primitive (.big (← big rev.reverse)))
      return .literal (.primitive (.number (← Numeral.value strict raw)))
    guard (Realm.scriptIdentifier name)
    return .name name

end Read

end JsProof.Test262.BinaryScript
