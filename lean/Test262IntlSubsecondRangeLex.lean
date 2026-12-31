import Test262IntlSubsecondSyntax
import ObjectIntlSubsecondRangePattern
import ObjectIntlSubsecondRangeProbe

/-!
Lex range messages as two nonempty ASCII clock fragments separated
by a single prescribed template substitution. The tag # is inaccessible
to the ordinary identifier scanner. No escaped substitution or other
template expression is permitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubsecondRange
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Subsecond
open Intl.Subsecond.Range
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open IntlDayPeriod (str)
open IntlSubsecond (Words)
abbrev Tokens := Runtime.Tokens

def clockChar (c : Char) := digit c || c == ':' || c == '.'

def literal (cs : List Char) : Option (Runtime.Lex.Part × List Char) := do
  let first := cs.takeWhile clockChar
  guard (!first.isEmpty)
  let after ← IntlDateFraction.consume (bytes "${usDateRangeSeparator}") (cs.dropWhile clockChar)
  let second := after.takeWhile clockChar
  guard (!second.isEmpty)
  let '`'::rest := after.dropWhile clockChar | none
  return (.symbol (.word (String.ofList ('#'::first ++ '#'::second))),rest)

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '`' then
    literal cs <|> IntlDateFraction.next line c cs <|>
      IntlDateFraction.extra (IntlDateFraction.template false "source") (c::cs)
  else IntlDateFraction.next line c cs

def lexAll := IntlLocaleCut.lexAll next

def interpolate (s : String) : Option Message := do
  let '#'::xs := bytes s | none
  let '#'::tail := xs.dropWhile clockChar | none
  let lead := xs.takeWhile clockChar
  guard (!lead.isEmpty && !tail.isEmpty && tail.all clockChar)
  return .twice (lead.map Char.toNat) (tail.map Char.toNat)

def extract (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "const",.word "usDateRangeSeparator",.eq,.word "new",.word "Intl",
    .dot,.word "DateTimeFormat",.lp,str "en-US",.comma,.lc,.word "dateStyle",.colon,
    str "short",.rc,.rp,.dot,.word "formatRangeToParts",.lp,.number 1,.star,
    .number 86400,.star,.number 1000,.comma,.number 366,.star,.number 86400,.star,
    .number 1000,.rp,.dot,.word "find",.lp,.lp,.word "part",.rp] ts
  let ts ← IntlDateFraction.arrow ts
  take [.word "part",.dot,.word "type",.same,str "literal",.both,.word "part",.dot,
    .word "source",.same,str "shared",.rp,.dot,.word "value",.semi] ts

def helper (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.star,.word "zip",.lp,.word "a",.comma,.word "b",.rp,.lc,
    .word "assert",.dot,.word "sameValue",.lp,.word "a",.dot,.word "length",.comma,
    .word "b",.dot,.word "length",.rp,.semi,.word "for",.lp,.word "let",.word "i",.eq,
    .number 0,.semi,.word "i",.word "<",.word "a",.dot,.word "length",.semi,.increment,
    .word "i",.rp,.lc,.word "yield"] ts
  let ts ← IntlDateFraction.immediate [.lb,.word "i",.comma,.word "a",.lb,.word "i",.rb,
    .comma,.word "b",.lb,.word "i",.rb,.rb,.semi,.rc,.rc,.word "function",.word "compare",
    .lp,.word "actual",.comma,.word "expected",.rp,.lc,.word "for",.lp,.word "const",.lb,
    .word "i",.comma,.word "actualEntry",.comma,.word "expectedEntry",.rb,.word "of",
    .word "zip",.lp,.word "actual",.comma,.word "expected",.rp,.rp,.lc] ts
  let ts ← IntlDateFraction.comparison false "type" ts
  let ts ← IntlDateFraction.comparison false "value" ts
  let ts ← IntlDateFraction.comparison false "source" ts
  take [.rc,.rc] ts
end JsProof.Test262.IntlSubsecondRange
