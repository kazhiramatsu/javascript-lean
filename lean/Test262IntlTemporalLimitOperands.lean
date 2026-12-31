import Test262IntlTemporalLimitChecks

/-!
Retain the selector type, source name, numeric conversion, signed
minimum-year alternative and includes needles from the Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open IntlDateFraction (take immediate arrow)
open JsProof.Test262.Runtime (Lexeme)

def string : Reader Text
  | ⟨.str value,_⟩::t => some (value,t)
  | _ => none

def signed : Reader Int
  | ⟨.minus,_⟩::⟨.number (n+1),_⟩::t => some (-Int.ofNat (n+1),t)
  | ⟨.number n,_⟩::t => some (n,t)
  | _ => none

def finish (m : Form) (k : Step) := take [.comma,.str (k.message m),.rp,.semi]

def contains (key : String) (ts : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← string (← take [.word key,.dot,.word "includes",.lp] ts)
  return (x,← take [.rp] t)

def readString (m : Form) (k : Step) (ts : Tokens) : Option (Expect × Tokens) := do
  let (a,t) ← contains (k.result m) (← take [.word "assert",.lp] ts)
  if k.low then
    let (b,t) ← contains (k.result m) (← take [.word "||"] t)
    return (.contains a (some b),← finish m k t)
  return (.contains a none,← finish m k t)

def field (m : Form) (k : Step) (ts : Tokens) : Option (Query × Tokens) := do
  let (key,t) ← string (← take [.plus,.word "findPart",.lp,.word (k.result m),.comma] ts)
  if m.range then
    let (side,t) ← string (← take [.comma] t)
    return (⟨key,some side⟩,← take [.rp] t)
  return (⟨key,none⟩,← take [.rp] t)

def readNumber (m : Form) (k : Step) (ts : Tokens) : Option (Expect × Tokens) := do
  if k.low then
    let t ← if k.kind = .date then take [.word (if m.range then "var" else "let")] ts
      else some ts
    let (selector,t) ← field m k (← take [.word "yearPart",.eq] t)
    let (a,t) ← signed (← take [.semi,.word "assert",.lp,.word "yearPart",.same] t)
    let (b,t) ← signed (← take [.word "||",.word "yearPart",.same] t)
    return (.equals selector a (some b),← finish m k t)
  let (selector,t) ← field m k (← take [.word "assert",.dot,.word "sameValue",.lp] ts)
  let (a,t) ← signed (← take [.comma] t)
  return (.equals selector a none,← finish m k t)

def check (m : Form) (k : Step) : Reader Expect :=
  if m.parts then readNumber m k else readString m k

end JsProof.Test262.IntlTemporalLimit
