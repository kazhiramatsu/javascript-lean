import Test262IntlRejectSyntax

/-!
Only a single String(options) interpolation is admitted in diagnostic
templates. Both sides are plain ASCII. The synthetic token cannot be
spelled as an identifier. All ordinary tokens use the Script lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedEmpty
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

inductive Test where
  | omitted | counted | poison | receivers
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  owner : Intl.Service
  test : Test
  deriving Repr, Lean.ToExpr

private def plain (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '$' && c != '`'

private def finish : List Char → Option (List Char)
  | [] => none
  | '`'::rest => some rest
  | c::rest => if plain c then finish rest else none

private def template : List Char → Option (List Char)
  | [] => none
  | '$'::'{'::rest => do
    let spelling := bytes "String(options)}"
    guard (rest.take spelling.length = spelling)
    finish (rest.drop spelling.length)
  | c::rest => if plain c then template rest else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    return ⟨.word "#StringOption",line⟩::(← scan n false (← template cs))
  | n+1,line,c::cs => do
    let (part,rest) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "large Intl.supportedLocalesOf Script"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Intl.supportedLocalesOf token"
  | some ts => .ok ts
end JsProof.Test262.IntlSupportedEmpty
