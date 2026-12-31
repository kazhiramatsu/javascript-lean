import Test262IntlNumberRebuildLex

/-!
Read all constructor argument lists, including a direct locale string
and an empty locale array. The two Number constants are independent
bindings. Every call site is included in the returned schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberRebuild
open Values Objects


open Intl.NumberRebuild (Locale Config)
open Intl.Options (ascii)
open PromiseMethod (take Reader)

def choice : Reader Config
  | ⟨.word "undefined",_⟩::t => some (.omitted,t)
  | ⟨.lc,_⟩::⟨.word "style",_⟩::⟨.colon,_⟩::⟨.str label,_⟩::t => do
    if label = ascii "percent" then return (.percent,← take [.rc] t)
    guard (label = ascii "currency")
    let t ← take [.comma,.word "currency",.colon,.str (ascii "EUR")] t
    if let ⟨.rc,_⟩::rest := t then return (.money,rest)
    return (.code,← take [.comma,.word "currencyDisplay",.colon,.str (ascii "code"),.rc] t)
  | ⟨.lc,_⟩::⟨.word k,_⟩::⟨.colon,_⟩::⟨v,_⟩::⟨.rc,_⟩::t => do
    let p ← match k,v with
      | "useGrouping",.word "true" => some Config.grouped
      | "useGrouping",.word "false" => some .bare
      | "minimumIntegerDigits",.number 2 => some .wide
      | "minimumFractionDigits",.number 6 => some .minimum
      | "maximumFractionDigits",.number 1 => some .maximum
      | "maximumSignificantDigits",.number 3 => some .three
      | "maximumSignificantDigits",.number 5 => some .five
      | _,_ => none
    return (p,t)
  | _ => none

def argument : Reader Operand
  | ⟨.word "num1",_⟩::t => some (.first,t)
  | ⟨.word "num2",_⟩::t => some (.second,t)
  | ts => do
    let (x,t) ← IntlPlainNumber.signed ts
    return (.literal x,t)

def call : Reader Call
  | ⟨.rp,_⟩::t => some (⟨.missing,.omitted,.missing⟩,t)
  | ⟨.str s,_⟩::⟨.rp,_⟩::t => do
    guard (s = ascii "pl")
    return (⟨.polish,.omitted,.missing⟩,t)
  | ⟨.lb,_⟩::⟨.rb,_⟩::⟨.rp,_⟩::t => some (⟨.empty,.omitted,.missing⟩,t)
  | ⟨.lb,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::t => do
    if s = ascii "pl" then return (⟨.singleton,.omitted,.missing⟩,← take [.rp] t)
    guard (s = ascii "de")
    let (opt,t) ← choice (← take [.comma] t)
    let (arg,t) ← argument (← take [.comma] t)
    return (⟨.german,opt,arg⟩,← take [.rp] t)
  | _ => none

def calls : Nat → Tokens → Option (List Call)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← call (← take [.word "compareFTPtoFormat",.lp] ts)
    return x::(← calls n (← take [.semi] t))

def parse (ts : Tokens) : Option Program := do
  let t ← take wrapper (← reducer ts)
  let (x,t) ← IntlPlainNumber.signed (← take [.word "const",.word "num1",.eq] t)
  let (y,t) ← IntlPlainNumber.signed (← take [.semi,.word "const",.word "num2",.eq] t)
  return ⟨x,y,← calls 24 (← take [.semi] t)⟩
end JsProof.Test262.IntlNumberRebuild
