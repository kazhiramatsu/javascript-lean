import Test262TemporalDisplayTableRows

/-!
Parse the loop, all calls and comparisons, and any final
out-of-range override. Check the no-LineTerminator restriction for
both the function-valued option and the exception callback.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

def same (ts : Tokens) := TemporalFractionalDigits.same ts

def callHead (name : String) (ts : Tokens) :=
  take [.word name,.dot,.word "toString",.lp] ts

def inline (name : String) (arg : List Runtime.Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← callHead name (← same ts)
  endTest (← take (arg ++ [.rp,.comma,.word "expected"]) t)

def assigned (name dest : String) (arg : List Runtime.Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← callHead name (← take [.word "const",.word dest,.eq] ts)
  let t ← same (← take (arg ++ [.rp,.semi]) t)
  endTest (← take [.word dest,.comma,.word "expected"] t)

def automatic (name : String) (ts : Tokens) : Option Mode := do
  let t ← inline name [] ts
  let t ← inline name [.lc,.word "fractionalSecondDigits",.colon,.str (ascii "auto"),.rc] t
  let [] ← take [.rc] t | none
  return .auto

def defaults (name : String) (ts : Tokens) : Option Mode := do
  let t ← assigned name "explicit" [.lc,.word "fractionalSecondDigits",.colon,.word "undefined",.rc] ts
  let t ← assigned name "implicit" [.lc,.rc] t
  let t ← callHead name (← take [.word "const",.word "lambda",.eq] t)
  let t ← TemporalLex.arrow (← take [.lp,.rp] t)
  let t ← same (← take [.lc,.rc,.rp,.semi] t)
  let t ← endTest (← take [.word "lambda",.comma,.word "expected"] t)
  let [] ← take [.rc] t | none
  return .defaults

def labeled (name : String) (arg : List Runtime.Lexeme) (expected : String)
    (id : Nat) (ts : Tokens) : Option Tokens := do
  let t ← callHead name (← same ts)
  take (arg ++ [.rp,.comma,.word expected,.comma,.word (TemporalInvalid.tag id),
    .comma,.rp,.semi]) t

def longForm (name : String) (ts : Tokens) : Option Mode := do
  let t ← labeled name [] "unbalancedAuto" 1 ts
  let t ← labeled name [.lc,.word "fractionalSecondDigits",.colon,.number 9,.rc] "unbalancedFull" 2 t
  let t ← labeled name [.lc,.word "smallestUnit",.colon,.str (ascii "nanoseconds"),.rc] "unbalancedFull" 3 t
  let [] ← take [.rc] t | none
  return .unbalanced

def overrideProgram (outside : List Decl) (ts : Tokens) :
    Option (Mode × Option (String × Call)) := do
  let [(name,_)] := outside | none
  let t ← take [.word "expected",.rb,.word "of",.word "tests",.rp,.lc,
    .word "const",.word "string",.eq] ts
  let t ← take [.lc,.word "smallestUnit",.comma,.word "fractionalSecondDigits",.colon] (← callHead name t)
  let ⟨.js (.number n),_⟩::t := t | none
  let t ← same (← take [.comma,.rc,.rp,.semi] t)
  let t ← take [.word "string",.comma,.word "expected",.comma,.word (TemporalInvalid.tag 0),
    .rp,.semi,.rc] t
  let t ← TemporalLex.arrow (← take [.word "assert",.dot,.word "throws",.lp,
    .word "RangeError",.comma,.lp,.rp] t)
  let t ← take [.lc,.word "smallestUnit",.colon] (← callHead name t)
  let (bad,t) ← string t
  let t ← take [.comma,.word "fractionalSecondDigits",.colon,.number n,.comma,.rc,.rp] t
  let [] ← endTest t | none
  return (.override n,some (name,⟨overrideBag bad n,none,none⟩))

def parse (ts : Tokens) : Option Program := do
  let (outside,f,xs,t) ← table ts
  let t ← take [.word "for",.lp,.word "const",.lb] t
  if let some t := take [.word "smallestUnit",.comma] t then
    let (mode,last) ← overrideProgram outside t
    return ⟨f,outside,"smallestUnit",mode,xs,last⟩
  let (name,t) ← TemporalFractionalDigits.receiver t
  if let some t := take [.comma,.word "unbalancedAuto",.comma,.word "unbalancedFull",
      .rb,.word "of",.word "tests",.rp,.lc] t then
    return ⟨f,outside,name,← longForm name t,xs,none⟩
  let t ← take [.comma,.word "expected",.rb,.word "of",.word "tests",.rp,.lc] t
  let mode ← automatic name t <|> defaults name t
  return ⟨f,outside,name,mode,xs,none⟩

end JsProof.Test262.TemporalDisplayTable
