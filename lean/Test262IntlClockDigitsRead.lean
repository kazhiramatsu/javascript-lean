import Test262IntlClockDigitsSyntax

/-!
Consume each binding, constructor, includes search and assertion in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlClockDigits
open Values (Text Number)
open Objects


open Intl.ClockDigits (Kind Form Row)
open Intl.Options (ascii)
open IntlDateFraction (take Reader)
open JsProof.Test262.Runtime (Lexeme)

def option (key : String) (f : Form) : List Lexeme :=
  [.word key,.colon,.str (ascii (Intl.ClockDigits.width f)),.comma]

def code (f : Form) : List Lexeme :=
  [.word "const",.word ("formatted" ++ tail f),.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.word "locale",.comma,.lc] ++
    (if f = .seconds then [] else option "hour" f ++ option "minute" f) ++
    option "second" f ++
    (if f = .fractional then [.word "fractionalSecondDigits",.colon,.number 3,.comma] else []) ++
    [.rc,.rp,.dot,.word "format",.lp,.word "time",.rp,.semi]

def expected (f : Form) := Lexeme.word ("expected" ++ tail f)

def assertion (f : Form) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word ("formatted" ++ tail f),.dot,
    .word "includes",.lp,expected f,.rp,.comma,.word "true",.comma,.word (message f),.rp,.semi]

def endTable : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "const",true⟩::t => some (⟨.word "const",true⟩::t)
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (xs,t) ← rows 4 (← take [.word "const",.word "localesAndResults",.eq,.lb] ts)
  let (date,t) ← stamp (← endTable t)
  let t ← take [.word "for",.lp,.word "const",.lb,.word "locale",.comma,expected .plain,
    .comma,expected .fractional,.comma,expected .two,.comma,expected .seconds,.rb,.word "of",
    .word "localesAndResults",.rp,.lc] t
  let t ← take (Intl.ClockDigits.forms.flatMap code) t
  let [] ← take (Intl.ClockDigits.forms.flatMap assertion ++ [.rc]) t | none
  return ⟨date,xs⟩

def verify := Intl.ClockDigits.verify
def Passed := Intl.ClockDigits.Passed

theorem verified {p} (ok : verify p = true) : Passed p := Intl.ClockDigits.passed ok
end JsProof.Test262.IntlClockDigits
