import Test262IntlHourCycleTokens

/-!
Read both Unicode extension programs. The helper calls are
distinguished by actual properties, including undefined reads,
not their descriptions. Preserve duplicated diagnostic literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

open IntlDateFraction (take)
open IntlTemporalStyle (msg)
open JsProof.Test262.Runtime (Lexeme)

def entry (c name : String) : Words :=
  [.lc,.word "locale",.colon,q "en-u-hc-h23",.comma,
   .word "hourCycle",.colon,q c,.comma,
   .word "resolved",.colon,.lc,.word "locale",.colon,q name,.comma,
   .word "hourCycle",.colon,q c,.comma,.rc,.rc,.comma]

def compared (k : String) : Words :=
  same ++ [.word "resolvedOptions",.dot,.word k,.comma,.word "resolved",.dot,.word k,
    .comma,msg ("Resolved " ++ k ++ " for locale=${locale} with hourCycle=${hourCycle}"),.rp,.semi]

def matrix (ts : Tokens) : Option Program := do
  let t ← take ([.word "var",.word "tests",.eq,.lb] ++ entry "h11" "en" ++
    entry "h23" "en-u-hc-h23" ++ [.rb,.semi]) ts
  let t ← take [.word "for",.lp,.word "var",.lc,.word "locale",.comma,.word "hourCycle",.comma,.word "resolved",
    .rc,.word "of",.word "tests",.rp,.lc,.word "var",.word "dtf",.eq,.word "new",.word "Intl",
    .dot,.word "DateTimeFormat",.lp,.word "locale",.comma,.lc,.word "hour",.colon,
    .str (ascii "numeric"),.comma,.word "hourCycle",.rc,.rp,.semi,.word "var",
    .word "resolvedOptions",.eq,.word "dtf",.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let [] ← take (compared "locale" ++ compared "hourCycle" ++ [.rc]) t | none
  return .locale

def helperCall (withHour : Bool) : Words :=
  (if withHour then [Lexeme.word "var"] else []) ++ [.word "resolved",.eq] ++ format ++
  [.word "locale",.comma,.lc] ++
  (if withHour then [.word "hour",.colon,q "2-digit",.comma] else []) ++
  [.word "hour12",.colon,.word "options",.dot,.word "hour12",.comma,
    .word "hourCycle",.colon,.word "options",.dot,.word "hourCycle",.comma,.rc] ++ resolve ++
  [.semi] ++ same ++ [.word "resolved",.dot,.word "locale",.comma,.word "expectedLocale",.comma,
    .word "message",.plus,q (if withHour then " (With hour option.)" else " (Without hour option.)"),
    .rp,.semi]

def invoke (ext hc flag : Bool) (note : String) : Words :=
  let base := Lexeme.word "defaultLocale"
  let tagged := Lexeme.word "defaultLocaleWithHourCycle"
  [.word "assertLocale",.lp,if ext then tagged else base,.comma,
    if ext && !flag && !hc then tagged else base,.comma,.lc] ++
  (if flag then [.word "hour12",.colon,.word "false",.comma] else []) ++
  (if hc then [.word "hourCycle",.colon,q "h23",.comma] else []) ++
  [.rc,.comma,q note,.rp,.semi]

/-- For either locale argument the four requests are both properties,
hour12 only, hourCycle only and neither, in that order. Message text is
not used to infer a property. The last group repeats one message. -/
def helperBlock (ext : Bool) (both flag clock neither : String) (ts : Tokens) : Option Tokens := do
  let t ← take (invoke ext true true both) ts
  let t ← take (invoke ext false true flag) t
  let t ← take (invoke ext true false clock) t
  take (invoke ext false false neither) t

def saved (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "defaultLocale",.eq,.word "getLocaleBaseName",.lp,.word "new",.word "Intl",
    .dot,.word "DateTimeFormat",.lp,.rp,.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale",
    .rp,.semi,.word "var",.word "defaultLocaleWithHourCycle",.eq,.word "defaultLocale",.plus,
    .str (ascii "-u-hc-h11"),.semi] ts
  let t ← take [.word "function",.word "assertLocale",.lp,.word "locale",.comma,.word "expectedLocale",.comma,
    .word "options",.comma,.word "message",.rp,.lc] t
  let t ← take (helperCall true ++ helperCall false ++ [.rc]) t
  let t ← helperBlock true
    "hour12 and hourCycle options and hc Unicode extension value are present."
    "hour12 option and hc Unicode extension value are present."
    "hourCycle option and hc Unicode extension value are present."
    "Only hc Unicode extension value is present." t
  let [] ← helperBlock false
    "hour12 and hourCycle options are present, but no hc Unicode extension value."
    "hourCycle option is present, but no hc Unicode extension value."
    "hourCycle option is present, but no hc Unicode extension value."
    "No options are present and no hc Unicode extension value." t | none
  return .helper

end JsProof.Test262.IntlHourCycle
