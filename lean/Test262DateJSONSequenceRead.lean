import Test262DateJSONSequenceTerms

/-! A try statement is accepted only for a primitive throw from the call itself. The new Error fallback has no normal-flow path on a successful proof. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)
open JsProof.Test262.Runtime (Tokens Lexeme)

def clearStatement := [Lexeme.word "called",.eq,.word "false",.semi]

def failed (ts : Tokens) : Option Tokens := do
  let u ← noLine (← take [.word "throw"] ts)
  let (_,k) ← string (← take [.word "new",.word "Error",.lp] u)
  take [.plus,.word "r",.rp,.semi] k

def tryStatement (ts : Tokens) : Option (List Statement × Tokens) := do
  let reset := take clearStatement ts
  let saved := take storeR (reset.getD ts)
  let (r,t) ← inner (saved.getD (reset.getD ts))
  let k ← take [.semi] t
  let u ← if saved.isSome then failed k else some k
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] u
  let ran := assertion t [.word "called",.comma,.word "true"]
  let (n,u) ← whole (← take (sameValue ++ [.word "e",.comma]) (ran.getD t))
  let (msg,rest) ← string (← take [.comma] u)
  let tail ← take [.plus,.word "e",.rp,.semi,.rc] rest
  let call := Statement.borrowed r (.thrown ⟨ran.isSome,n,msg⟩)
  return (if reset.isSome then [.clear,call] else [call],tail)

def savedObject (ts : Tokens) : Option Tokens := do
  let t ← take [.eq,.lc,.word "toISOString",.colon,.word "function",.lp,
    .word "a",.rp,.lc,.word "called",.eq,.word "true",.semi] ts
  let t ← assertion t [.word "this",.comma,.word "o"]
  let t ← assertion t [.word "a",.comma,.word "undefined"]
  let t ← assertion t [.word "arguments",.dot,.word "length",.comma,.number 0]
  let t ← take [.word "obj",.semi,.rc,.rc,.semi] (← returnsToken t)
  let t ← take [.word "var",.word "obj",.eq,.lc,.rc,.semi] t
  let t ← take clearStatement t
  ending (← take (sameValue ++ startCall ++ [.word "o",.rp,.comma,.word "obj"]) t)

def readStatement : Tokens → Option (List Statement × Tokens)
  | ⟨.word "called",_⟩::t => do
    return ([.clear],← take [.eq,.word "false",.semi] t)
  | ⟨.word "var",_⟩::⟨.word "asserted",_⟩::t => do
    return ([.declareAsserted],← take [.eq,.word "false",.semi] t)
  | ⟨.word "var",_⟩::⟨.word "o",_⟩::t => do
    return ([.capture],← savedObject t)
  | ⟨.word "try",_⟩::⟨.lc,_⟩::t => tryStatement t
  | ts => do
    let (s,tail) ← comparison ts <|> typeErrorCheck ts
    return ([s],tail)

def methodHead := [Lexeme.word "Date",.dot,.word "prototype",.dot]

def readHeader (ts : Tokens) : Option (Header × Tokens) := do
  let t ← take [.word "var",.word "called",.semi,.word "var",.word "dateToJSON",.eq] ts
  let t ← take (methodHead ++ [.word "toJSON",.semi]) t
  let t ← take (sameValue ++ methodHead ++ [.word "hasOwnProperty",.lp,
    .str (ascii "toJSON"),.rp,.comma]) t
  let (own,t) ← boolean t
  let t ← take (endAssert ++ sameValue ++ [.word "typeof",.word "dateToJSON",.comma]) t
  let (s,t) ← string t
  let t ← take (endAssert ++ [.word "var",.word "invalidDate",.eq,.word "new",.word "Date",
    .lp,.rp,.semi]) t
  let t ← take [.word "invalidDate",.dot,.word "setTime",.lp,.word "NaN",.rp,.semi] t
  let t ← take (sameValue ++ [.word "JSON",.dot,.word "stringify",.lp,.lc,
    .word "p",.colon,.word "invalidDate",.rc,.rp,.comma]) t
  let (out,t) ← string t
  let t ← take (endAssert ++ sameValue ++ [.word "dateToJSON",.dot,.word "length",.comma]) t
  let (n,t) ← whole t
  return (⟨own,s,out,n⟩,← take endAssert t)

end JsProof.Test262.DateJSONSequence
