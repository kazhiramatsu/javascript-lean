import ObjectIntlLegacyMatchArgs
import Test262PromiseMethodLex

/-!
Read complete callback bodies. No harness shadowing or intervening
effects are permitted. Match the initializer to the service and option
record rather than picking a computation from the source path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacyMatch
open Values Objects


open Intl.LegacyMatch
open Intl.Options (ascii)
open PromiseMethod (take)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseMethod.lexAll

structure Program where
  calls : List Setup
  deriving Repr, Lean.ToExpr

def verify (p : Program) := !p.calls.isEmpty

def literal : Setup → List Lexeme
  | .utc => [.comma,.lc,.word "timeZone",.colon,.str (ascii "UTC"),.rc]
  | .euros => [.comma,.lc,.word "style",.colon,.str (ascii "currency"),.comma,
      .word "currency",.colon,.str (ascii "EUR"),.rc]
  | _ => []

def read (a : Setup) (ts : Tokens) : Option (Setup × Tokens) := do
  let start : List Lexeme := [.word a.service.name,.lp,.str (ascii a.tag)]
  let rest ← take (start ++ literal a ++ [.rp,.semi,.rc,.rp,.semi]) ts
  return (a,rest)

def one (ts : Tokens) : Option (Setup × Tokens) := do
  let rest ← take [.word "testForUnwantedRegExpChanges",.lp,.word "function",.lp,.rp,.lc,
    .word "new",.word "Intl",.dot] ts
  read .collation rest <|> read .calendar rest <|> read .utc rest <|>
    read .numerals rest <|> read .euros rest

def all : Nat → Tokens → Option (List Setup)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,ts => do
    let (a,t) ← one ts
    return a::(← all n t)

def parse (ts : Tokens) := (all (ts.length+1) ts).map Program.mk

end JsProof.Test262.IntlLegacyMatch
