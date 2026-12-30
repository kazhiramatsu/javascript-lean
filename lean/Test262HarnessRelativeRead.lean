import Test262HarnessRelativeRun

/-!
All arguments are signed nonzero integers or unsigned integer literals, except the string input paired with NaN. Parse every unentered Error branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessRelative
open Objects Objects.Dates
open Values (Text Number)
open GeneratorMeta (unpack guarded ascii V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

namespace Decode
def head := take [.word "assertRelativeDateMs",.lp,.word "new",.word "Date",.lp]

def args : Nat → Tokens → Option (List Int × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← DateRelative.integer t
    if let some t := take [.comma] t then
      let (xs,t) ← args n t
      return (x::xs,t)
    pure ([x],← take [.rp] t)

def good : Nat → Tokens → Option (DateRelative.Program × Tokens)
  | 0,t => some ([],t)
  | n+1,t => do
    let some t' := head t | return ([],t)
    let (xs,t) ← args 7 t'
    let fields ← DateAppearance.parts xs
    let (expected,t) ← DateRelative.integer (← take [.comma] t)
    let (rest,t) ← good n (← take [.rp,.semi] t)
    pure (⟨fields,expected⟩::rest,t)

def fault (t : Tokens) : Option (Failure × Tokens) := do
  if let some (s,t) := textToken t then
    return (.againstNaN s,← take [.rp,.comma,.word "NaN",.rp,.semi] t)
  let (xs,t) ← args 7 t
  let input ← match xs with
    | [n] => some (Input.millis n)
    | _ => Input.fields <$> DateAppearance.parts xs
  let (x,t) ← DateRelative.integer (← take [.comma] t)
  pure (.unequal input x,← take [.rp,.semi] t)

def failBranch (t : Tokens) : Option Tokens := do
  let t ← tight (← take [.lc,.word "throw"] t)
  let (_,t) ← textToken (← take [.word "new",.word "Error",.lp] t)
  take [.rp,.semi,.rc] t

def failures : Nat → Tokens → Option (List Failure)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let t ← take [.word "thrown",.eq,.word "null",.semi,.word "try",.lc] t
    let (row,t) ← fault (← head t)
    let t ← failBranch (← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "thrown",
      .eq,.word "err",.semi,.rc,.word "if",.lp,.bang,.word "thrown",.rp] t)
    let t ← failBranch (← take [.word "else",.word "if",.lp,.word "thrown",.dot,
      .word "constructor",.word "#neq",.word "Test262Error",.rp] t)
    pure (row::(← failures n t))
end Decode

def parse (ts : Tokens) : Option Program := do
  let (normal,t) ← Decode.good 20 (← take [.word "var",.word "thrown",.semi] ts)
  pure ⟨normal,← Decode.failures 10 t⟩

end JsProof.Test262.HarnessRelative
