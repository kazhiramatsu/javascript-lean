import Test262IntlTemporalStyleTokens
import ObjectIntlHourCycleDefault

/-!
Keep line information and exact template text. Only fixed
template holes and side-effect-free messages are admitted. Defaults
use strict equality and short-circuit OR on the loaded code strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

open IntlDateFraction (take Reader)
open IntlTemporalStyle (msg)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '|','|'::'='::_ => none
  | '|','|'::tail => some (.symbol (.word "||"),tail)
  | ch,rest => IntlTemporalStyle.next line ch rest

def lexAll := IntlLocaleCut.lexAll next

inductive Program
  | date | time | numeric | defaultData | locale | helper
  deriving Lean.ToExpr, DecidableEq, Repr

def q (s : String) := Lexeme.str (ascii s)

def format : Words := [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp]
def resolve : Words := [.rp,.dot,.word "resolvedOptions",.lp,.rp]
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]

def assign (binding : String) (option : Words) : Words :=
  [.word "let",.word binding,.eq] ++ format ++
  [.word "locale",.comma,.lc,.word "hour",.colon,q "numeric"] ++ option ++
  [.rc] ++ resolve ++ [.dot,.word "hourCycle",.semi]

def across (x id : String) : Words :=
  [.word x,.same,q id]

def shortForm (x : String) :=
  across x "h11" ++ [.word "||"] ++ across x "h12"

def longForm (x : String) :=
  across x "h23" ++ [.word "||"] ++ across x "h24"

def memberTest (b : Words) (note : String) :=
  [.word "assert",.lp] ++ b ++ [.comma,q note,.rp,.semi]

def defaults (ts : Tokens) : Option Program := do
  let t ← take ([.word "let",.word "locales",.eq,.lb] ++
    (names.map Lexeme.str).intersperse .comma ++ [.rb,.semi] ++
    [.word "for",.lp,.word "let",.word "locale",.word "of",.word "locales",.rp,.lc]) ts
  let t ← take (assign "hcDefault" [] ++
    memberTest (shortForm "hcDefault" ++ [.word "||"] ++ longForm "hcDefault")
      "hcDefault is one of [h11, h12, h23, h24]") t
  let t ← take (assign "hour12" [.comma,.word "hour12",.colon,.word "true"] ++
    memberTest (shortForm "hour12") "hour12 is one of [h11, h12]") t
  let t ← take (assign "hour24" [.comma,.word "hour12",.colon,.word "false"] ++
    memberTest (longForm "hour24") "hour24 is one of [h23, h24]") t
  let t ← take ([.word "if",.lp] ++ shortForm "hcDefault" ++ [.rp,.lc] ++ same ++
    [.word "hour12",.comma,.word "hcDefault",.comma,q "hour12 matches hcDefault",.rp,.semi,
     .rc,.word "else",.lc] ++ same ++
    [.word "hour24",.comma,.word "hcDefault",.comma,q "hour24 matches hcDefault",.rp,.semi,.rc]) t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "hour24",.comma,.str (ascii "h23"),.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "hour12",.comma,.word "locale",.same,
    .str (ascii "ja"),.word "?",.str (ascii "h11"),.colon,.str (ascii "h12"),.rp,.semi,.rc] t | none
  return .defaultData

end JsProof.Test262.IntlHourCycle
