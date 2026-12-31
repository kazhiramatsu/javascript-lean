import Test262IntlTemporalWeekdaySyntax

/-!
The some predicate consumes its argument as a substring. Consume
the failure explanation even when its evaluation cannot throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWeekday
open Values (Text Number)
open Objects


open Intl.TemporalLimit (Calendar Shape)
open Intl.TemporalWeekday
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate)
open JsProof.Test262.Runtime (Lexeme)
open IntlTemporalLimit (operand name assign boundName)

def extra (txt source : String) := take [.comma,.str (ascii (txt ++ ", got: ")),
    .plus,.word source,.rp,.semi]

def test (key list resultName msg : String) (declare : Bool)
    (ts : Tokens) : Option Tokens := do
  let t ← if declare then take [.word "var"] ts else some ts
  let t ← take [.word key,.eq,.word list,.dot,.word "some",.lp,.word "function",.lp,
    .word "d",.rp,.lc,.word "return"] t
  let t ← immediate [.word resultName,.dot,.word "includes",.lp,.word "d",.rp,.semi,
    .rc,.rp,.semi,.word "assert",.lp,.word key] t
  extra msg resultName t

def dayCheck (resultName msg : String) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.lp,.word resultName,.dot,.word "includes",.lp] ts
  let (value,t) ← string t
  return (value,← extra msg resultName (← take [.rp] t))

def shortClock (ts : Tokens) : Option (List Text × Tokens) := do
  let t ← bound .dateTime false (← formatter true ts)
  let t ← take [.word "dtfDateTime",.dot,.word "format",.lp,.word "minDateTime",.rp,.semi]
      (← assign "minDTResult" t)
  let (names,t) ← array true t
  return (names,← test "hasDTWeekday" "shortWeekdays" "minDTResult"
    "min datetime formatted with weekday should include a weekday name" true t)

def textResult (high : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let key := boundName high ++ "Result"
  let t ← test "hasWeekday" "weekdays" key
    (boundName high ++ " date formatted with weekday should include a weekday name") (!high) ts
  dayCheck key (boundName high ++ " date result includes day " ++ if high then "13" else "19") t

def singleText (ts : Tokens) : Option Program := do
  let form : Form := ⟨false,false⟩
  let t ← invocation form false "minResult" ts
  let (names,t) ← array false t
  let (a,t) ← textResult false t
  let (b,t) ← textResult true (← invocation form true "maxResult" t)
  let (short,[]) ← shortClock t | none
  return ⟨form,names,short,a,b⟩

def intervalText (names : List Text) (ts : Tokens) : Option Program := do
  let form : Form := ⟨true,false⟩
  let t ← invocation form false "result" ts
  let t ← test "hasWeekday" "weekdays" "result"
    "formatRange with extreme dates should include weekday names" true t
  let (a,t) ← dayCheck "result" "formatRange result includes min day 19" t
  let (b,[]) ← dayCheck "result" "formatRange result includes max day 13" t | none
  return ⟨form,names,[],a,b⟩

end JsProof.Test262.IntlTemporalWeekday
