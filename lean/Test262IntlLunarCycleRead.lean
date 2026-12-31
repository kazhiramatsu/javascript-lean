import ObjectIntlLunarCycleRun
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax

/-!
Read both Chinese variants and the English counters. The arrow body
and source order are fixed, while every expected text is data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLunarCycle
open Values (Text Number)
open Objects


open Intl.Options (ascii)
open IntlDateFraction (take Reader arrow)
open JsProof.Test262.Runtime (Lexeme)

abbrev Program := Intl.LunarCycle.Program
abbrev Site := Intl.LunarCycle.Site
abbrev Tokens := Runtime.Tokens

def typeNote := "`actual[${i}].type should be ${eType}`"
def valueNote := "`actual[${i}].value should be ${eValue}`"

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '`',_ => IntlDateFraction.extra typeNote (c::cs) <|> IntlDateFraction.extra valueNote (c::cs)
  | '<','='::more => some (.symbol (.word "<="),more)
  | '=','='::more => some (.symbol (.word "=="),more)
  | '>',_ => some (.symbol (.word ">"),cs)
  | '?',_ => some (.symbol (.word "?"),cs)
  | _,_ => Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

def text : Reader Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def record (ts : Tokens) : Option (Intl.NumberSpan.Item × Tokens) := do
  let (key,t) ← text (← take [.lc,.word "type",.colon] ts)
  let (v,t) ← text (← take [.comma,.word "value",.colon] t)
  return (⟨key,v,.shared⟩,← take [.rc,.comma] t)

def chinese (ts : Tokens) : Option Program := do
  let t ← take [.word "df",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
       .str (ascii "zh-u-ca-chinese"),.comma,.lc,.word "year",.colon,.str (ascii "numeric"),.rc,
       .rp,.semi,.word "const",.word "date",.eq,.word "new",.word "Date",.lp,.number 2019,.comma,
       .number 5,.comma,.number 1,.rp,.semi,.word "const"] ts
  match t with
  | ⟨.word "formatted",_⟩::t => do
    let (a,t) ← text (← take [.eq,.word "df",.dot,.word "format",.lp,.word "date",.rp,.semi,.word "const",.word "expected",
       .eq,.lb] t)
    let (b,t) ← text (← take [.comma] t)
    let [] ← take [.rb,.semi,.word "assert",.lp,.word "expected",.dot,.word "includes",.lp,.word "formatted",.rp,
       .rp,.semi] t | none
    return .whole a b
  | ⟨.word "actual",_⟩::t => do
    let (x,t) ← record (← take [.eq,.word "df",.dot,.word "formatToParts",.lp,.word "date",.rp,.semi,.word "const",
       .word "expected",.eq,.lb] t)
    let (y,t) ← record t
    let (z,t) ← record t
    let t ← take [.rb,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "Array",.dot,.word "isArray",.lp,
       .word "actual",.rp,.comma,.word "true",.comma,.str (ascii "actual is Array"),.rp,.semi,
       .word "if",.lp,.word "actual",.dot,.word "length",.word "<=",.number 2,.rp,.lc,
       .word "expected",.dot,.word "shift",.lp,.rp,.semi,.rc,.word "actual",.dot,.word "forEach",
       .lp,.lp,.lc,.word "type",.comma,.word "value",.rc,.comma,.word "i",.rp] t
    let [] ← take [.lc,.word "const",.lc,.word "type",.colon,.word "eType",.comma,.word "value",.colon,
       .word "eValue",.rc,.eq,.word "expected",.lb,.word "i",.rb,.semi,.word "assert",.dot,
       .word "sameValue",.lp,.word "type",.comma,.word "eType",.comma,.word typeNote,.rp,.semi,
       .word "assert",.dot,.word "sameValue",.lp,.word "value",.comma,.word "eValue",.comma,
       .word valueNote,.rp,.semi,.rc,.rp,.semi] (← arrow t) | none
    return .components [x,y,z]
  | _ => none

def increment (key counter : String) : List Lexeme :=
  [.word counter,.addEq,.lp,.word "part",.dot,.word "type",.word "==",.str (ascii key),
   .rp,.word "?",.number 1,.colon,.number 0,.semi]

def english (ts : Tokens) : Option Program := do
  let t ← take [.word "df",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,
       .str (ascii "en-u-ca-chinese"),.comma,.lc,.word "year",.colon,.str (ascii "numeric"),.rc,
       .rp,.semi,.word "let",.word "parts",.eq,.word "df",.dot,.word "formatToParts",.lp,
       .word "new",.word "Date",.lp,.rp,.rp,.semi,.word "var",.word "relatedYearCount",.eq,
       .number 0,.semi,.word "var",.word "yearNameCount",.eq,.number 0,.semi,.word "parts",.dot,
       .word "forEach",.lp,.word "function",.lp,.word "part",.rp,.lc] ts
  let t ← take (increment "relatedYear" "relatedYearCount") t
  let t ← take (increment "yearName" "yearNameCount") t
  let [] ← take [.rc,.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "relatedYearCount",.word ">",
       .number 0,.comma,.word "true",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
       .word "yearNameCount",.word ">",.number 0,.comma,.word "true",.rp,.semi] t | none
  return .counts

def parse : Tokens → Option Program
  | ⟨.word "let",_⟩::t => english t
  | ⟨.word "const",_⟩::t => chinese t
  | _ => none

def verify := Intl.LunarCycle.verify
def Passed := Intl.LunarCycle.Passed
theorem verified {site p} (ok : verify site p = true) : Passed site p :=
  Intl.LunarCycle.verified ok
end JsProof.Test262.IntlLunarCycle
