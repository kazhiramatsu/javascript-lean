import Test262HarnessRestoreRun

/-!
Read each options object and presence assertion independently. The
expected value is parsed separately from the literal and getter body.
A line break before a return expression would change the getter result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessRestore
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame asValue)
open DescriptorScripts (readKey requested)
open HarnessProbe (defineTokens logical small)

def lex := HarnessProbe.lex

def readKeyInit (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← take [.word "var",.word "obj",.semi,.word "var",.word "prop",.eq] ts
  if let some rest := take [.str (ascii "prop"),.semi] ts then return (false,rest)
  return (true,← take [.word "Symbol",.lp,.number 1,.rp,.semi] ts)

def input (ts : Tokens) : Option (Input × Tokens) := do
  let (sym,ts) ← readKeyInit ts
  let ts ← take [.word "var",.word "desc",.eq,.lc,.word "enumerable",.colon] ts
  let (e,ts) ← logical ts
  let (c,ts) ← logical (← take [.comma,.word "configurable",.colon] ts)
  if let some rest := take [.comma,.word "writable",.colon] ts then
    let (w,rest) ← logical rest
    let (v,rest) ← small (← take [.comma,.word "value",.colon] rest)
    return (⟨sym,e,c,.data w,v⟩,← take [.rc,.semi] rest)
  let ts ← take [.comma,.word "get",.lp,.rp,.lc,.word "return"] ts
  let (v,ts) ← small (← tight ts)
  let ts ← take [.semi,.rc,.comma,.word "set",.lp,.rp,.lc,.rc,.rc,.semi] ts
  return (⟨sym,e,c,.accessor,v⟩,ts)

def assertions : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def readStep (ts : Tokens) : Option (Step × Tokens) := do
  let ts ← take [.word "obj",.eq,.lc,.rc,.semi] ts
  let args := [Lexeme.word "obj",.comma,.word "prop",.comma,.word "desc"]
  let ts ← take (defineTokens ++ args ++ [.rp,.semi,.word "verifyProperty",.lp] ++ args) ts
  let (flag,ts) ← match take [.comma,.lc,.word "restore",.colon] ts with
    | some rest => do
      let (v,rest) ← logical rest
      pure (v,← take [.rc] rest)
    | none => some (false,ts)
  let ts ← take ([.rp,.semi] ++ assertions ++ [.word "Object",.dot,.word "prototype",
    .dot,.word "hasOwnProperty",.dot,.word "call",.lp,.word "obj",.comma,
    .word "prop",.rp,.comma]) ts
  let (b,ts) ← logical ts
  return (⟨flag,b⟩,← take [.rp,.semi] ts)

def fieldCheck (name : String) := assertions ++
  [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "obj",.comma,.word "prop",
   .rp,.dot,.word name,.comma,.word "desc",.dot,.word name,.rp,.semi]

def globalCheck (ts : Tokens) : Option Program := do
  let (.globalObject config,ts) ← HarnessProbe.target ts | none
  let ts ← take [.word "verifyProperty",.lp,.word "this",.comma,.str (ascii "Object"),
    .comma,.lc,.word "configurable",.colon] ts
  let (expected,ts) ← logical ts
  let [] ← take [.rc,.rp,.semi] ts | none
  return .globalCheck config expected

def parse (ts : Tokens) : Option Program := do
  if let some g := globalCheck ts then return g
  let (p,ts) ← input ts
  let (a,ts) ← readStep ts
  let (b,ts) ← readStep ts
  let ts ← take (assertions ++ [.word "obj",.lb,.word "prop",.rb,.comma]) ts
  let (n,ts) ← small ts
  let ts ← take [.rp,.semi] ts
  if ts.isEmpty then return .pair ⟨p,a,b,n,false⟩
  let [] ← take (fieldCheck "get" ++ fieldCheck "set") ts | none
  return .pair ⟨p,a,b,n,true⟩

end JsProof.Test262.HarnessRestore
