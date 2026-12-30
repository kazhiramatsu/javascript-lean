import Test262HarnessMatrixCoverage

/-!
The reset body fixes the order of descriptor mutation and creation.
Each request contains a reset and a checked call. Projected names are
read on both sides of the colon. The source supplies both field order
and values for every row.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)
open HarnessProbe (logical readAttribute)

def lex := HarnessProbe.lex

def start (ts : Tokens) : Option ((Bool × Bool) × Tokens) := do
  let (sym,ts) ← HarnessRestore.readKeyInit ts
  let ts ← take [.word "function",.word "reset",.lp,.word "desc",.rp,.lc] ts
  let value := take [.word "desc",.dot,.word "value",.eq,.word "prop",.semi] ts
  let ts ← if value.isSome then take [.word "obj",.eq] (value.getD ts)
    else take [.word "obj",.eq,.lc,.rc,.semi] ts
  let base := if value.isSome then [Lexeme.lc,.rc] else [.word "obj"]
  let ts ← take (HarnessProbe.defineTokens ++ base ++ [.comma,.word "prop",.comma,.word "desc",
    .rp,.semi,.rc,.word "function",.word "checkDesc",.lp,.word "desc",.rp,.lc]) ts
  return ((sym,value.isSome),ts)

def field (ts : Tokens) : Option (Copy × Tokens) := do
  let (toKey,ts) ← readAttribute ts
  let (fromKey,ts) ← readAttribute (← take [.colon,.word "desc",.dot] ts)
  return (⟨toKey,fromKey⟩,ts)

def maybeValue (ts : Tokens) : Option (Option Text × Tokens) := do
  let some rest := take [.word "value",.colon] ts | return (none,ts)
  let (x,t) ← textToken rest
  return (some x,← take [.comma] t)

def argument (ts : Tokens) : Option (Projection × Tokens) := do
  if let some t := take [.word "desc"] ts then return (.whole,t)
  let (v,ts) ← maybeValue (← take [.lc] ts)
  let (a,ts) ← field ts
  if let some t := take [.rc] ts then return (.fields v a none,t)
  let (b,ts) ← field (← take [.comma] ts)
  return (.fields v a (some b),← take [.rc] ts)

def request (ts : Tokens) : Option (Projection × Tokens) := do
  let ts ← take [.word "reset",.lp,.word "desc",.rp,.semi,.word "assert",.lp,
    .word "verifyProperty",.lp,.word "obj",.comma,.word "prop",.comma] ts
  let (p,ts) ← argument ts
  return (p,← take [.rp,.rp,.semi] ts)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (e,ts) ← logical (← take [.word "checkDesc",.lp,.lc,.word "enumerable",.colon] ts)
  if let some rest := take [.comma,.word "configurable",.colon] ts then
    let (c,rest) ← logical rest
    let (w,rest) ← logical (← take [.comma,.word "writable",.colon] rest)
    return (⟨e,w,c,true⟩,← take [.rc,.rp,.semi] rest)
  let (w,ts) ← logical (← take [.comma,.word "writable",.colon] ts)
  let (c,ts) ← logical (← take [.comma,.word "configurable",.colon] ts)
  return (⟨e,w,c,false⟩,← take [.rc,.rp,.semi] ts)

end JsProof.Test262.HarnessMatrix
