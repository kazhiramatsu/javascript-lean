import Test262IntlDatePlainSyntax

/-!
Require the complete for-of body, all source assertions and the correct reference find predicate. No line break is allowed before the arrow or between return and its operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open TemporalLex (word take arrow)
open IntlNumeral.Read (template)

def prefixWords : List Lexeme := [.word "const",.word "timeZoneDisplayName",.eq,.word "dtf",
  .dot,.word "formatToParts",.lp,.word "Date",.dot,.word "UTC",.lp]

def reference (ts : Tokens) : Option (Option (List Nat) × Tokens) := do
  let some tail := take prefixWords ts | return (none,ts)
  let (ns,t) ← dateArgs 7 tail
  let t ← take [.rp,.dot,.word "find",.lp,.lp,.lc,.word "type",.rc,.rp] t
  let ⟨.js (.word "type"),false⟩::t ← take [.lc,.word "return"] (← arrow t) | none
  return (some ns,← take [.same,.str (ascii "timeZoneName"),.semi,.rc,.rp,.dot,.word "value",.semi] t)

def method (pair parts : Bool) :=
  (if pair then "formatRange" else "format") ++ (if parts then "ToParts" else "")

def assertions (s : Intl.DatePlain.Shape) (parts : Bool) : List Lexeme :=
  let message := s.family.name ++ " with timeZoneName = $" ++ "{timeZoneNameStyle}"
  let check := template ("can format a " ++ message)
  if parts then
    [.word "assert",.lp,.word "Array",.dot,.word "isArray",.lp,.word "result",.rp,.comma,
      check,.rp,.semi,.word "for",.lp,.word "const",.lc,.word "type",.rc,.word "of",
      .word "result",.rp,.lc,.word "assert",.dot,.word "notSameValue",.lp,.word "type",
      .comma,.str (ascii "timeZoneName"),.comma,
      template ("formatting a " ++ message ++ " should not print a time zone"),.rp,.semi,.rc]
  else
    [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word "result",.comma,
      .str (ascii "string"),.comma,check,.rp,.semi,.word "assert",.dot,.word "sameValue",
      .lp,.word "result",.dot,.word "indexOf",.lp,.word "timeZoneDisplayName",.rp,
      .comma,.minus,.number 1,.comma,
      template ("\"$" ++ "{result}\" should not include $" ++ "{timeZoneDisplayName}"),.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let (locale,t) ← TemporalLex.string (← take [.word "const",.word "locale",.eq] ts)
  let (order,t) ← labels 6 (← take [.semi,.word "const",.word "timeZoneNameStyles",.eq,.lb] t)
  let (id,t) ← word (← take [.semi,.word "const"] t)
  let (s,pair) ← select id
  let (left,t) ← temporal s t
  let (right,t) ← if pair then do
      let (right,t) ← temporal s (← take [.word "const",.word (key s ++ "2")] t)
      pure (some right,t)
    else pure (none,t)
  let t ← take [.word "for",.lp,.word "const",.word "timeZoneNameStyle",.word "of",
    .word "timeZoneNameStyles",.rp,.lc,.word "const",.word "dtf",.eq,.word "new",
    .word "Intl",.dot,.word "DateTimeFormat",.lp,.word "locale",.comma,.lc,
    .word "timeZoneName",.colon,.word "timeZoneNameStyle",.rc,.rp,.semi] t
  let (ref,t) ← reference t
  let args : List Lexeme := if pair then [.comma,.word (key s ++ "2")] else []
  let [] ← take ([.word "const",.word "result",.eq,.word "dtf",.dot,
    .word (method pair ref.isNone),.lp,.word id] ++ args ++ [.rp,.semi] ++
    assertions s ref.isNone ++ [.rc]) t | none
  return ⟨s,locale,order,left,right,ref⟩

end JsProof.Test262.IntlDatePlain
