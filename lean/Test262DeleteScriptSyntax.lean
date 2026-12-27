import Test262DeleteOrdinary

/-!
Delete, unary expressions, assertions and short-circuiting in small
ordinary Scripts. Retain line terminators and inspect the entire input,
including syntactically required but unreachable diagnostics.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Runtime.Tokens

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if digit c then
      let (tokens,tail) ← Compound.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line tokens (← scan fuel false tail)
    if c == '~' then return ⟨.word "~",line⟩ :: (← scan fuel false cs)
    if let '|'::'|'::tail := c::cs then
      guard (!(tail.head? == some '='))
      return ⟨.word "||",line⟩ :: (← scan fuel false tail)
    if let '!'::'='::'='::tail := c::cs then
      return ⟨.word "!==",line⟩ :: (← scan fuel false tail)
    if c.toNat == 194 then
      let d::rest := cs | none
      guard (d.toNat == 160)
      return ← scan fuel line rest
    let (part,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel part.after tail
    return part.emit line more

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported delete expression"
  | some ts => .ok ts

inductive Operator where
  | discard | kind | negate | complement | minus | plus
  deriving Repr, Lean.ToExpr

inductive Index where
  | fixed (value : V)
  | binding (name : String)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | literal (v : V)
  | name (x : String)
  | member (x : String) (k : Index)
  | text (val : Text) (i : Nat)
  | construct (ctor : String)
  | object (entries : List (Key × V))
  | call
  | unary (op : Operator) (arg : Expr)
  | remove (arg : Expr)
  | either (left right : Expr)
  deriving Repr, Lean.ToExpr

def Expr.legal (strict : Bool) : Expr → Bool
  | .remove (.name _) => !strict
  | .remove arg | .unary _ arg => arg.legal strict
  | .either x y => x.legal strict && y.legal strict
  | _ => true

inductive Compare where
  | same | eq | ne
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (name : String) (init : Option Expr)
  | function (name : String)
  | callback
  | set (target : Target) (expr : Expr)
  | discard (expr : Expr)
  | expect (expr : Expr) (cmp : Compare) (expected : V) (suffix : Option Expr)
  | caught (name : String) (v : V)
  deriving Repr, Lean.ToExpr

def Statement.legal (strict : Bool) : Statement → Bool
  | .declare _ init => init.all (Expr.legal strict)
  | .function _ | .callback => true
  | .set _ e | .discard e => e.legal strict
  | .expect e _ _ diag => e.legal strict && diag.all (Expr.legal strict)
  | .caught .. => !strict

def Statement.observed : Statement → Bool
  | .expect .. | .caught .. => true
  | _ => false

structure Program where
  code : List Statement
  deriving Repr, Lean.ToExpr
end JsProof.Test262.DeleteScript
