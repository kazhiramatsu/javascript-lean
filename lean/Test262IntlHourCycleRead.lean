import ObjectIntlHourCycleStyle
import Test262IntlHourCycleLocaleRead

/-!
Recognize the ordinary numeric and both style loops independently.
The first timeStyle extension loop has no verifyProperty calls.
The plain numeric variant checks every result except the omitted
hour control, where all three properties are absent.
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

def schema : Words := [.word "const",.word "dataPropertyDesc",.eq,.lc,.word "writable",.colon,.word "true",.comma,
    .word "enumerable",.colon,.word "true",.comma,.word "configurable",.colon,.word "true",.rc,
    .semi]

def table : Words :=
  [.word "const",.word "hcValues",.eq,.lb] ++ (codes.map fun c => Lexeme.str c.id).intersperse .comma ++
  [.rb,.semi,.word "const",.word "hour12Values",.eq,.lb] ++
  (shortCodes.map fun c => Lexeme.str c.id).intersperse .comma ++ [.rb,.semi]

def property (name : String) : Words :=
  [.word "verifyProperty",.lp,.word "resolvedOptions",.comma,q name,.comma,
    .word "dataPropertyDesc",.rp,.semi]

def probesFor (flag : Bool) : Words :=
  if flag then property "hourCycle" ++ property "hour12" else []

def test (k : String) (e : Words) : Words :=
  same ++ [.word "resolvedOptions",.dot,.word k,.comma] ++ e ++ [.rp,.semi]

def omitted := test "hourCycle" [.word "undefined"] ++ test "hour12" [.word "undefined"]
def checkedCycle :=
  test "hourCycle" [.word "hcValue"] ++
    test "hour12" [.word "hour12Values",.dot,.word "includes",.lp,.word "hcValue",.rp]
def checkedOption := test "hourCycle" [q "h23"] ++ test "hour12" [.word "false"]
def checkedFamily :=
  [.word "assert",.lp,.word "hour12Values",.dot,.word "includes",.lp,.word "resolvedOptions",.dot,
    .word "hourCycle",.rp,.rp,.semi] ++ test "hour12" [.word "true"]

def styleName (time : Bool) := if time then "timeStyle" else "dateStyle"

def styleLoop (time : Bool) : Words :=
  let field := styleName time
  [.word "for",.lp,.word "const",.word field,.word "of",.lb] ++
    (widths.map fun w => Lexeme.str w.label).intersperse .comma ++ [.rb,.rp,.lc] ++
  same ++ format ++ [.lb,.rb,.comma,.lc,.word field,.rc] ++ resolve ++
    [.dot,.word field,.comma,.word field,.comma,
      msg ("Should support " ++ field ++ "=${" ++ field ++ "}"),.rp,.semi]

def headOf (numeric time : Bool) : Words :=
  if numeric then [.word "hour",.colon,q "numeric"] else [.word (styleName time)]

def assigned (id : Lexeme) (bag : Words) : Words :=
  [.word "resolvedOptions",.eq] ++ format ++ [id,.comma,.lc] ++ bag ++ [.rc] ++ resolve ++ [.semi]

def each (numeric time ext : Bool) : Words :=
  let id := if ext then msg "de-u-hc-${hcValue}" else if numeric then msg "en-US" else q "en-US"
  let bag := headOf numeric time ++
    (if ext then (if numeric then [] else [.comma])
    else [.comma,.word "hourCycle",.colon,.word "hcValue"])
  [.word "for",.lp,.word "const",.word "hcValue",.word "of",.word "hcValues",.rp,.lc,
    .word "const"] ++ assigned id bag ++
    (if numeric || time then checkedCycle else omitted) ++
    probesFor (numeric || (time && !ext)) ++ [.rc]

def hidden : Words :=
  assigned (q "fr") [.word "hourCycle",.colon,q "h12",.comma,.word "hour12",.colon,
    .word "false",.comma] ++
  test "hour" [.word "undefined",.comma,q "Precondition: hour should not be included by default"] ++
  omitted

def trio (numeric time : Bool) (ts : Tokens) : Option Tokens := do
  let id := if numeric then msg else q
  let first := headOf numeric time ++ [.comma]
  let hc := [Lexeme.word "hourCycle",.colon,q "h23"]
  let flag := [Lexeme.word "hour12",.colon,.word "true",.comma]
  let on := numeric || time
  let tail := (if on then checkedFamily else omitted) ++ probesFor on
  let t ← take ([.word "let"] ++ assigned (id "en-US-u-hc-h12") (first ++ hc) ++
    (if on then checkedOption else omitted) ++ probesFor on) ts
  let t ← take (assigned (id "fr") (first ++ flag ++ hc) ++ tail) t
  take (assigned (id "fr-u-hc-h24") (first ++ flag) ++ tail) t

def rest (numeric time : Bool) (ts : Tokens) : Option Program := do
  let t ← if numeric then some ts else take (styleLoop time) ts
  let t ← take (each numeric time true) t
  let t ← take (each numeric time false) t
  let t ← trio numeric time t
  let [] ← take (if numeric then hidden else [.rc]) t | none
  return if numeric then .numeric else if time then .time else .date

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "var",_⟩::⟨.word "tests",_⟩::_ => matrix ts
  | ⟨.word "var",_⟩::_ => saved ts
  | ⟨.word "let",_⟩::_ => defaults ts
  | _ =>
    let t ← take table ts
    if let some t := take schema t then
      if let ⟨.word "for",_⟩::_::_::⟨.word "timeStyle",_⟩::_ := t then rest false true t
      else rest true false t
    else rest false false t

end JsProof.Test262.IntlHourCycle
