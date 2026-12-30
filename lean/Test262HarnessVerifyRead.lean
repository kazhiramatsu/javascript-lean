import Test262HarnessVerifyAtom

/-!
Accept only direct assertions, synchronous throws callbacks and the
guarded two-message diagnostic. No assignment, ignored tail or different
constructor in an exception assertion can pass through the reader.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

def finish (ts : Tokens) : Option Tokens := do
  if let some rest := take [.rp,.semi] ts then return rest
  let (_,ts) ← textToken (← take [.comma] ts)
  take [.rp,.semi] ts

def assertion (ts : Tokens) : Option (Assertion × Tokens) := do
  let ts ← take [.word "assert"] ts
  if let some rest := take [.lp] ts then
    let (c,t) ← call rest
    return (⟨c,.success⟩,← finish t)
  if let some rest := take [.dot,.word "sameValue",.lp] ts then
    let (c,t) ← call rest
    return (⟨c,.success⟩,← finish (← take [.comma,.word "true"] t))
  let ts ← take [.dot,.word "throws",.lp,.word "Test262Error",.comma] ts
  let ts ← match take [.word "function",.lp,.rp,.lc] ts with
    | some rest => some rest
    | none => do take [.arrow,.lc] (← tight (← take [.lp,.rp] ts))
  let (c,t) ← call ts
  return (⟨c,.raises⟩,← finish (← take [.semi,.rc] t))

def assertions : Nat → Tokens → Option (List Assertion)
  | _,[] => some []
  | 0,_ => none
  | n+1,t::ts => do
    let (a,ts) ← assertion (t::ts)
    return a::(← assertions n ts)

def diagnostic (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "threw",.eq,.word "false",.semi,.word "var",
    .word "object",.eq] ts
  let ts ← take (HarnessProbe.defineTokens ++ [.lc,.rc,.comma,.str (ascii "prop"),
    .comma,.lc,.word "value",.colon]) ts
  let (n,ts) ← HarnessProbe.small ts
  let ts ← take [.rc,.rp,.semi,.word "try",.lc] ts
  let (.provided .object x (.value v),ts) ← call ts | none
  let ts ← HarnessProbe.catchStart (← take [.semi] ts)
  let ts ← take [.word "if",.lp,.word "err",.dot,.word "message",.word "#neq"] ts
  let (msg,ts) ← textToken ts
  let ts ← HarnessProbe.throwEnd (← take [.rp,.lc] ts)
  let [] ← HarnessProbe.catchEnd ts | none
  return ⟨.diagnostic n,[⟨.provided .object x (.value v),.caught msg⟩]⟩

def parse (ts : Tokens) : Option Program := do
  if let some test := diagnostic ts then return test
  let (setup,ts) ← declaration ts
  return ⟨setup,← assertions 12 ts⟩

end JsProof.Test262.HarnessVerify
