import Test262IntlConstructorLocalesRows

/-!
Parse the constructor, default resolution, destructuring patterns, two
matcher orders, assertion kind and RangeError checks including all input.
Require a line boundary for ASI after DurationFormat's matcher list, and
reject line breaks before the arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConstructorLocales
open Values Objects


open Intl.ConstructorLocales
open Intl.Options (ascii)
open PromiseMethod (take sameLine)

namespace Read

def who (f : Family) : Words := [.word "new",.word "Intl",.dot,.word f.service.name,.lp]
def resolved : Words := [.dot,.word "resolvedOptions",.lp,.rp,.dot,.word "locale"]

def pair (f : Family) : Words :=
  let left := f.choices.headD .lookup
  let right := f.choices.tail.headD .fit
  [.lb,.str left.name,.comma,.str right.name,.rb]

def make (f : Family) : Words :=
  let key : Words := if f = .segmenter then [] else [.colon,.word "matcher"]
  who f ++ [.word "locales",.comma,.lc,.word "localeMatcher"] ++ key ++ [.rc,.rp]

def same (v : String) : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word v] ++ resolved ++
    [.comma,.word "expected",.comma,.word "name",.rp,.semi]

def inner (f : Family) (bad : Bool) : Words :=
  let matcher := if f = .segmenter then "localeMatcher" else "matcher"
  let key : Words := if bad then [] else [.word "expected",.comma]
  let list := if bad then "errorTests" else "tests"
  [.word "for",.lp,.word "const",.lb,.word "locales",.comma] ++ key ++
    [.word "name",.comma,.word "matchers",.eq] ++ pair f ++
    [.rb,.word "of",.word list,.rp,.lc,.word "for",.lp,.word "const",.word matcher,
      .word "of",.word "matchers",.rp,.lc]

def assertion (f : Family) : Words :=
  if f = .segmenter then
    [.word "const",.word "segmenter",.eq] ++ make f ++
      [.semi,.word "const",.word "actual",.eq,.word "segmenter"] ++ resolved ++
      [.semi,.word "assert",.lp,.word "expected",.dot,.word "includes",.lp,.word "actual",
       .rp,.comma,IntlNumeral.Read.template "${name}: expected one of ${expected}, found ${actual}",
       .rp,.semi]
  else [.word "const",.word "rtf",.eq] ++ make f ++ [.semi] ++ same "rtf"

-- An ExpressionStatement before } admits automatic semicolon insertion.
-- Consume at most one explicit terminator and require the closing brace.
def callbackEnd (t : Tokens) : Option Tokens :=
  take [.rc,.comma,.word "name",.rp,.semi,.rc,.rc] ((take [.semi] t).getD t)

def loops (f : Family) (ts : Tokens) : Option Tokens := do
  let t ← take (inner f false ++ assertion f ++ [.rc,.rc]) ts
  let t ← take (inner f true ++ [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.word "function",.lp,.rp,.lc] ++ make f) t
  callbackEnd t

def each (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "const",.lb,.word "locales",.comma,
    .word "expected",.comma,.word "name",.rb,.word "of",.word "tests",.rp,.lc,
    .word "matchers",.dot,.word "forEach",.lp,.lp,.word "matcher",.rp] ts
  guard (sameLine t)
  take ([.arrow,.lc,.word "const",.word "drf",.eq] ++ make .duration ++ [.semi] ++
    same "drf" ++ [.rc,.rp,.semi,.rc,.semi]) t

def introTokens (ts : Tokens) : Option (Family × Tokens) := do
  let ⟨.word service,_⟩::t ← take [.word "const",.word "defaultLocale",.eq,.word "new",
    .word "Intl",.dot] ts | none
  let f ← match service with
    | "ListFormat" => some Family.list
    | "RelativeTimeFormat" => some .relative
    | "DurationFormat" => some .duration
    | "Segmenter" => some .segmenter
    | _ => none
  let t ← take ([.lp,.rp] ++ resolved ++ [.semi]) t
  if f = .duration then
    let t ← take ([.word "const",.word "matchers",.eq] ++ pair f) t
    guard (!sameLine t)
    return (f,t)
  return (f,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← Read.introTokens ts
  let t ← take [.word "const",.word "tests",.eq,.lb] t
  let (rows,t) ← Read.rows f (if f = .segmenter then 12 else 7) t
  let [] ← (if f = .duration then Read.each t else (Read.errors t).bind (Read.loops f)) | none
  return ⟨f,rows⟩
end JsProof.Test262.IntlConstructorLocales
