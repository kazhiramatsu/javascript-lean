import ObjectIntlTestOptionsSites
import Test262IntlSignSyntax

/-!
Decode all call sites, the exact testOptions records and the nine-field
forEach loop. The helper roster is fixed separately from the service's
option table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTestOptions
open Values Objects


open Intl.TestOptions
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSign.lexAll
abbrev Program := List Site

namespace Read
abbrev Words := IntlSign.Read.Words
abbrev literal := IntlSign.Read.literal

def call (s : Intl.Service) (k ty : String) (args : Words) : Words :=
  [.word "testOption",.lp,.word "Intl",.dot,.word s.name,.comma,literal k,
    .comma,literal ty,.comma] ++ args ++ [.rp,.semi]

def option (key : String) : Words :=
  [.comma,.lc,.word key,.colon,.word "true",.rc]

def flag (k : Flag) : Words :=
  let fallback := if k = .punctuation then "false" else "undefined"
  let extra : Words := match k with
    | .punctuation => []
    | .numeric => option "isOptional"
    | .hour12 false => option "noReturn"
    | .hour12 true => [.comma,.lc,.word "extra",.colon,.lc,.word "any",.colon,.lc,
      .word "hour",.colon,literal "numeric",.comma,.word "minute",.colon,literal "numeric",.rc,.rc,.rc]
  call k.service k.key "boolean" ([.word "undefined",.comma,.word fallback] ++ extra)

def caseFirst : Words :=
  call .collator "caseFirst" "string" ([.lb,literal "upper",.comma,literal "lower",.comma,
    literal "false",.rb,.comma,.word "undefined"] ++ option "isOptional")

def dateLoop : Words :=
  [.word "getDateTimeComponents",.lp,.rp,.dot,.word "forEach",.lp,.word "function",.lp,
    .word "component",.rp,.lc,.word "testOption",.lp,.word "Intl",.dot,.word "DateTimeFormat",
    .comma,.word "component",.comma,literal "string",.comma,.word "getDateTimeComponentValues",
    .lp,.word "component",.rp,.comma,.word "undefined"] ++ option "isILD" ++ [.rp,.semi,.rc,.rp,.semi]

def scripts : List (Words × Program) :=
  [(flag .punctuation,[.flag .punctuation]),
   (flag .numeric ++ caseFirst,[.flag .numeric,.text .caseFirst]),
   (flag (.hour12 true) ++ flag (.hour12 false),[.flag (.hour12 true),.flag (.hour12 false)]),
   (dateLoop,components.map fun c => .text (.field c))]

def choose (ts : Tokens) : List (Words × Program) → Option Program
  | [] => none
  | (tokens,result)::rest =>
    match take tokens ts with
    | some [] => some result
    | _ => choose ts rest

end Read

def parse (ts : Tokens) := Read.choose ts Read.scripts
end JsProof.Test262.IntlTestOptions
