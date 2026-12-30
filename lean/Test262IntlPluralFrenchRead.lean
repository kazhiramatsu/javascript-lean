import ObjectIntlPluralFrench
import Test262IntlDateFractionSyntax

/-!
The only extra numeric and template tokens are complete lexical forms. Every trailing delimiter and each expected category are read from the source before comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralFrench
open Values Objects


open Intl.PluralFrench
open Intl.Options (ascii)
open IntlDateFraction (take extra)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme

def terms : List Term := [.million,.mixed,.micro]

def diag (compact : Bool) := "`" ++ form compact ++ " notation: ${value}`"

def lex : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,c::cs => do
    let (p,tail) ← (if c = '`' then [false,true].findSome? (fun b => extra (diag b) (c::cs))
      else if c = '1' then terms.findSome? (fun x => extra x.source (c::cs))
      else none) <|> Runtime.Lex.read false line c cs
    let t ← lex fuel p.after tail
    return p.emit line t

def lexAll (s : String) : Result Tokens :=
  match lex (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported French plural token"

structure Row where
  term : Term
  standard : Text
  compact : Text
  deriving Repr, Lean.ToExpr
abbrev Program := List Row

def rows : List Term → IntlDateFraction.Reader Program
  | [],ts => some ([],ts)
  | x::xs,ts => do
    let ⟨.str standard,_⟩::t ← take [.lc,.word "value",.colon,.word x.source,.comma,
      .word "standard",.colon] ts | none
    let ⟨.str compact,_⟩::t ← take [.comma,.word "compact",.colon] t | none
    let (rest,tail) ← rows xs (← take [.comma,.rc,.comma] t)
    return (⟨x,standard,compact⟩::rest,tail)

def ctor (b : Bool) : Words := [.word "var",.word ("pr" ++ form b),.eq,.word "new",.word "Intl",
  .dot,.word "PluralRules",.lp,.str (ascii "fr"),.comma,.lc,.word "notation",.colon,
  .str (ascii (form b)),.rc,.rp,.semi]

def check (b : Bool) : Words := [.word "assert",.dot,.word "sameValue",.lp,
  .word ("pr" ++ form b),.dot,.word "select",.lp,.word "value",.rp,.comma,.word (form b),
  .comma,.word (diag b),.rp,.semi]

def suffix : Words := [.rb,.semi] ++ ctor false ++ ctor true ++
  [.word "for",.lp,.word "var",.lc,.word "value",.comma,.word "standard",.comma,.word "compact",
    .rc,.word "of",.word "values",.rp,.lc] ++ check false ++ check true ++ [.rc]

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← rows terms (← take [.word "var",.word "values",.eq,.lb] ts)
  let [] ← take suffix t | none
  return p

end JsProof.Test262.IntlPluralFrench
