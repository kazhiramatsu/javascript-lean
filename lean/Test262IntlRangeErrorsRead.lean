import Test262IntlRangeErrorsSyntax
import Test262PromiseMethodLex

/-!
Parse the full declarations and delayed calls in the range error
fragment. A poison or Symbol binding is usable only after initialization.
Respect line restrictions both after throw and before an arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Scene (V)
open Intl.Endpoints (Method)
open Intl.Options (ascii)
open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll
namespace Read

def errorBody (ts : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp,.lc,.word "throw"] ts
  let ⟨.word "new",false⟩::t := t | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t

def options (ts : Tokens) (name key : String) : Option Tokens := do
  errorBody (← take [.word "const",.word name,.eq,.lc,.word key,.colon,.word "function"] ts)

def receiver (ts : Tokens) (f : Setup) : Option Tokens :=
  take [.word f.name,.eq,.word "new",.word "Intl",.dot,.word f.service.name,.lp] ts

def ordinary (ts : Tokens) : Option (Setup × Tokens) := do
  let t ← take [.word "const"] ts
  if let some more := receiver t .number then
    return (.number,← take [.rp,.semi] more)
  let t ← receiver t .plural
  if let some more := take [.rp,.semi] t then return (.plural,more)
  return (.us,← take [.str (ascii "en-US"),.rp,.semi] t)

def date (ts : Tokens) : Option (Setup × Tokens) := do
  let t ← receiver (← take [.word "var"] ts) .date
  let t ← take [.rp,.semi] t
  match take [.word "var",.word "date",.eq,.word "new",.word "Date",.lp,.rp,.semi] t with
  | some more => some (.date,more)
  | none => some (.missing,t)

def now (ts : Tokens) : Option (Setup × Tokens) := do
  let t ← take [.word "const",.word "date",.eq,.word "Date",.dot,.word "now",.lp,.rp,.semi] ts
  let t ← options t "objectValueOf" "valueOf"
  let t ← options t "objectToString" "toString"
  let t ← receiver (← take [.word "const"] t) .now
  return (.now,← take [.lb,.str (ascii "pt-BR"),.rb,.rp,.semi] t)

def declare (ts : Tokens) : Setup → Option Tokens
  | .now => take [.word "const",.word "s",.eq,.word "Symbol",.lp,.str [49],.rp,.semi] ts
  | .missing => do errorBody (← take [.word "var",.word "poison",.eq,.lc,.word "valueOf"] ts)
  | _ => none

def term (f : Setup) (declared : Bool) : Reader Term
  | ⟨.word "undefined",_⟩::t => some (undef,t)
  | ⟨.word "NaN",_⟩::t => some (.literal (.number .nan),t)
  | ⟨.word "Infinity",_⟩::t => some (.literal (.number .posInfinity),t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.literal (.number .negInfinity),t)
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 999)
    return (.literal (.number (.ofNat n)),t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => do
    guard (n ≤ 999)
    return (.literal (.number (Number.ofNat n).negate),t)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::t => do
    guard (n ≤ 999)
    return (.symbol n,t)
  | ⟨.word "s",_⟩::t => do
    guard (f = .now ∧ declared = true)
    return (.sharedSymbol,t)
  | ⟨.word "date",_⟩::t =>
    if f = .date then some (.date,t)
    else if f = .now then some (.now,t) else none
  | ⟨.word "objectValueOf",_⟩::t => do
    guard (f = .now)
    return (.poison false,t)
  | ⟨.word "objectToString",_⟩::t => do
    guard (f = .now)
    return (.poison true,t)
  | ⟨.word "poison",_⟩::t => do
    guard (f = .missing ∧ declared = true)
    return (.poison false,t)
  | _ => none

def arguments (f : Setup) (declared : Bool) : Reader Arguments
  | ⟨.rp,_⟩::ts => some (.none,ts)
  | ts => do
    let (a,t) ← term f declared ts
    if let ⟨.rp,_⟩::more := t then return (.one a,more)
    let (b,t) ← term f declared (← take [.comma] t)
    return (.both a b,← take [.rp] t)

def expected : String → Option Failure
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .marker
  | _ => none

def callback : Tokens → Option Tokens
  | ⟨.word "function",_⟩::t => take [.lp,.rp,.lc] t
  | ⟨.lp,_⟩::⟨.rp,_⟩::⟨.arrow,false⟩::⟨.lc,_⟩::t => some t
  | _ => none

def method (f : Setup) (name : String) : Option Method :=
  match f.service,name with
  | .dateTime,"formatRange" => some .date
  | .dateTime,"formatRangeToParts" => some .dateParts
  | .number,"formatRange" => some .number
  | .number,"formatRangeToParts" => some .numberParts
  | .plural,"selectRange" => some .plural
  | _,_ => none

def trial (f : Setup) (declared : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let ⟨.word err,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  let e ← expected err
  let t ← callback (← take [.comma] t)
  let ⟨.word name,_⟩::t ← take [.word f.name,.dot] t | none
  let op ← method f name
  let (args,t) ← arguments f declared (← take [.lp] t)
  let t ← (take [.semi,.rc] t <|> take [.rc] t)
  return (⟨op,args,e⟩,← PromiseMethod.message t)

def loop (f : Setup) : Nat → Bool → Tokens → Option (List Trial)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,declared,t => do
    if let some more := declare t f then
      guard (!declared)
      return ← loop f n true more
    let (item,rest) ← trial f declared t
    return item :: (← loop f n declared rest)
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.ordinary ts <|> Read.date ts <|> Read.now ts
  return ⟨s,← Read.loop s (t.length+1) false t⟩

end JsProof.Test262.IntlRangeErrors
