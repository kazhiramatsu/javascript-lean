import Test262IntlCalendarChoiceRows

/-!
Retain all option and extension calls even if a different service
table causes the first assertion to interrupt the loop. No recovery
from an unrecognized suffix or a second independent script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCalendarChoice
open Values (Text Number)
open Objects


open Intl.CalendarChoice
open Intl.Options (ascii)
open IntlDateFraction (Reader take arrow)
open IntlNumeral.Read (text rows comma)
open IntlTemporalStyle (msg)

def available (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "tests",.eq,.lb] ts
  let (dates,t) ← rows text (t.length+1) t
  let t ← take [.semi,.word "for",.lp,.word "const",.word "calendar",.word "of",.word "tests",.rp,.lc,
    .word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc,.word "calendar",.rc,.rp,.semi,.word "const",.word "options",
    .eq,.word "formatter",.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "options",.dot,.word "calendar",.comma,
    .word "calendar",.comma,.str (ascii "Resolved calendar"),.rp,.semi,.rc,.word "const",
    .word "aliases",.eq,.lb] t
  let (aliases,t) ← rows pair (t.length+1) t
  let t ← take [.semi,.word "for",.lp,.word "const",.lb,.word "alias",.comma,.word "calendar",.rb,.word "of",
    .word "aliases",.rp,.lc,.word "const",.word "formatter",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.str (ascii "en"),.comma,.lc,.word "calendar",.colon,
    .word "alias",.rc,.rp,.semi,.word "const",.word "options",.eq,.word "formatter",.dot,
    .word "resolvedOptions",.lp,.rp,.semi] t
  let [] ← take [.word "assert",.dot,.word "sameValue",.lp,.word "options",.dot,.word "calendar",.comma,
    .word "calendar",.comma,.str (ascii "Resolved alias "),.plus,.word "alias",.rp,.semi,.rc] t | none
  return .direct dates aliases

def checkOne (label : String) :=
  take [.word "assert",.lp,.word "availableCalendars",.dot,.word "includes",.lp,.word label,
    .dot,.word "resolvedOptions",.lp,.rp,.dot,.word "calendar",.rp,.comma,
    msg "${calendar} should fall back to an available calendar",.rp,.semi]

def unavailable (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "availableCalendars",.eq,.lb] ts
  let (dates,t) ← rows text (t.length+1) t
  let t ← take [.semi,.word "for",.lp,.word "const",.word "calendar",.word "of",.word "TemporalHelpers",.dot,
    .word "NotYetSupportedCalendars",.rp,.lc,.word "const",.word "option",.eq,.word "new",
    .word "Intl",.dot,.word "DateTimeFormat",.lp,.str (ascii "en"),.comma,.lc,.word "calendar",
    .rc,.rp,.semi] t
  let t ← checkOne "option" t
  let t ← take [.word "const",.word "uExtension",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    msg "en-u-ca-${calendar}",.rp,.semi] t
  let [] ← take [.rc] (← checkOne "uExtension" t) | none
  return .unavailable dates

def islamicCheck (label mode : String) :=
  take [.word "assert",.lp,.word "expected",.dot,.word "includes",.lp,.word label,.dot,
    .word "resolvedOptions",.lp,.rp,.dot,.word "calendar",.rp,.comma,
    .str (ascii ("'islamic' calendar " ++ mode ++ " falls back to 'islamic-tbla' or is ignored")),.rp,.semi]

def fallbackRead (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "expected",.eq,.lb,.str (ascii "islamic-tbla"),.comma,.word "new",
    .word "Intl",.dot,.word "DateTimeFormat",.lp,.str (ascii "en"),.rp,.dot,
    .word "resolvedOptions",.lp,.rp,.dot,.word "calendar",.rb,.semi] ts
  let t ← take [.word "const",.word "islamic",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc,.word "calendar",.colon,.str (ascii "islamic"),.rc,.rp,.semi] t
  let t ← islamicCheck "islamic" "option" t
  let t ← take [.word "const",.word "islamicUExtension",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.str (ascii "en-u-ca-islamic"),.rp,.semi] t
  let [] ← islamicCheck "islamicUExtension" "u extension" t | none
  return .fallback

def overCheck (x y field note : String) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word x,.dot,.word field,.comma,
    .word y,.dot,.word field,.comma,.str (ascii ("'islamic-rgsa' calendar " ++ note)),.rp,.semi]

def ignoredRead (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "defaultOptions",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en"),.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi,.word "assert",.dot,
    .word "notSameValue",.lp,.word "defaultOptions",.dot,.word "calendar",.comma,
    .str (ascii "islamic-rgsa"),.comma,.str (ascii "Precondition failed"),.rp,.semi] ts
  let t ← take [.word "const",.word "option",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en"),.comma,.lc,.word "calendar",.colon,.str (ascii "islamic-rgsa"),.rc,.rp,
    .dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← overCheck "option" "defaultOptions" "calendar" "option is ignored" t
  let t ← take [.word "const",.word "uExtension",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en-u-ca-islamic-rgsa"),.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← overCheck "uExtension" "defaultOptions" "locale" "u extension is removed from the locale" t
  let t ← overCheck "uExtension" "defaultOptions" "calendar" "u extension is ignored" t
  let t ← take [.word "const",.word "hebrewOptions",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.str (ascii "en-u-ca-hebrew"),.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← take [.word "const",.word "overridden",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
    .str (ascii "en-u-ca-hebrew"),.comma,.lc,.word "calendar",.colon,.str (ascii "islamic-rgsa"),
    .rc,.rp,.dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let t ← overCheck "overridden" "hebrewOptions" "locale"
    "option does not remove the calendar u extension" t
  let [] ← overCheck "overridden" "hebrewOptions" "calendar"
    "option does not override the calendar u extension" t | none
  return .ignored

def parse (ts : Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::_ => matrix ts
  | ⟨.word "const",_⟩::⟨.word second,_⟩::_ =>
    match second with
    | "fmt1" => canonicalization ts
    | "tests" => available ts
    | "availableCalendars" => unavailable ts
    | "expected" => fallbackRead ts
    | "defaultOptions" => ignoredRead ts
    | _ => none
  | _ => none

end JsProof.Test262.IntlCalendarChoice
