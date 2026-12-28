import Test262ChainFlow
import Test262Lex
import ObjectArrayIteratorBody
import Test262FunctionNewRealm

/-!
ECMA-262 §12.8. A decimal digit following ?. excludes the optional access punctuator. The expression is then parsed as an ordinary conditional using the existing positional decimal lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainOperand
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops run Runs run_iff)
open Objects.Iteration

inductive Stream where
  | call (tokens : Tokens)
  | conditional (tokens : Lex.Tokens)
  deriving Lean.ToExpr

namespace Scanner
open Runtime.Lex (Part)

/-- The ordinary call grammar additionally admits an ellipsis token.
It still forbids optional access directly before a decimal digit. -/
def part (line : Bool) : Char → List Char → Option (Part × List Char)
  | '.','.'::'.'::cs => some (.symbol (.word "..."),cs)
  | c,cs => Optional.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← part line c cs
    let rest ← scan n p.after t
    pure (p.emit line rest)

theorem not_optional {c : Char} (isDigit : digit c = true) (cs : List Char) (line : Bool) :
    part line '?' ('.'::c::cs) = none := Optional.no_digit isDigit line cs

/-- The expression lexer has no bare assignment operator. Consume only
the declaration prefix using Runtime.Lex. Stop on the exact final token.
All text following the equals sign goes through the decimal lexer. -/
def consume : Nat → List Lexeme → Bool → List Char → Option (List Char)
  | _,[],_,cs => some cs
  | 0,_::_,_,_ | _+1,_::_,_,[] => none
  | n+1,k::ks,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space b => consume n (k::ks) b t
    | .symbol q =>
      guard (k = q)
      consume n ks false t

def afterDecl (cs : List Char) :=
  consume (cs.length+1) [.word "const",.word "value",.eq] false cs

end Scanner

def lex (body : String) : JsProof.Result Stream := do
  let cs := bytes body
  match Scanner.afterDecl cs with
  | some suffix =>
    let text := String.ofList suffix
    if bytes text = suffix then pure (.conditional (← Lex.lexAll text))
    else JsProof.reject "optional" "decimal suffix requires byte-preserving input"
  | none =>
    match Scanner.scan (cs.length+1) false cs with
    | some ts => pure (.call ts)
    | none => JsProof.reject "optional" "unsupported optional call token"

end JsProof.Test262.ChainOperand
