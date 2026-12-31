import Test262FunctionCallVectorsFailure

/-! Primitive operands, one-digit fractional literals, and one explicit ordinary object binding. Directives and the postfix increment preserve lexical restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionCallVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open DescriptorScripts (Store)
open FunctionThis (Family ctor target)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)

abbrev scheme := ArgumentLengthView.scheme
abbrev plain := ArgumentLengthView.plain
abbrev lexAll := ArgumentLengthView.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := ArgumentLengthView.lexed spelling ok

def primitive : Tokens → Option (V × Tokens)
  | ⟨.tenths n d,_⟩::t => do
    guard (n ≤ 128 ∧ d < 10)
    return (.primitive (.number (← Decimal.ofRatio false (n * 10 + d) 10)),t)
  | ⟨.word "NaN",_⟩::t => some (.primitive (.number .nan),t)
  | t => do
    let (d,t) ← FunctionProxyMetadata.value t
    return (.primitive d,t)

def input (bound : Bool) : Tokens → Option (V × Tokens)
  | ⟨.word "obj",_⟩::t => if bound then some (ordinary,t) else none
  | t => primitive t

def source : Tokens → Option (V × Tokens)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (ordinary,t)
  | t => primitive t

def items (read : Tokens → Option (V × Tokens)) (stop : Lexeme) :
    Nat → Tokens → Option (List V × Tokens)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← read t
    if let some t := take [stop] t then return ([v],t)
    let (vs,t) ← items read stop n (← take [.comma] t)
    return (v::vs,t)

def args (read : Tokens → Option (V × Tokens)) (stop : Lexeme) (t : Tokens) :=
  if let some t := take [stop] t then some ([],t) else items read stop 32 t

def family : Tokens → Option (Family × Tokens)
  | ⟨.word "Number",_⟩::t => some (.number,t)
  | ⟨.word "Boolean",_⟩::t => some (.boolean,t)
  | ⟨.word "String",_⟩::t => some (.string,t)
  | ⟨.word "Object",_⟩::t => some (.object,t)
  | _ => none

def opening := take [.word "function",.word "fun",.lp,.rp,.lc,.rc,.word "var",.word "global",
  .eq,.word "this",.semi]

def loop (id : String) (ts : Tokens) : Option (List V × Tokens) := do
  let t ← take [.word "var",.word id,.eq,.lb] ts
  let (vs,t) ← items source .rb 32 t
  let t ← take [.semi,.word "for",.lp,.word "var",.word "i",.eq,.number 0,
    .comma,.word "sz",.eq,.word id,.dot,.word "length",.semi,.word "i",.word "<",
    .word "sz",.semi,.word "i"] t
  return (vs,← take [.increment,.rp,.lc,.word "var",.word "f",.eq,
    .word "function",.lp,.rp,.lc] (← tight t))

def catchLoop (ts : Tokens) : Option Tokens := do
  let ⟨.str _,_⟩::t ← take [.rp,.semi,.rc,.semi,.word "var",.word "msg",.eq] ts | none
  take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "f",.comma,
    .word "msg",.rp,.semi,.rc] t

end JsProof.Test262.FunctionCallVectors
