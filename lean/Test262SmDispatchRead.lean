import Test262SmDispatchRun

/-!
Parse direct throws and calls through the saved builtin separately. assertThrowsValue invokes the argument itself. The identifier suffix in outer_throw_42 does not determine the actual argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmDispatch
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish numberToken textToken)
open SmDelegate (need delegate eqCheck endCheck terminal produced)
open SmShell (Read argument)

abbrev lex := SmDelegate.lex

def definitions (ts : Tokens) : Option (Nat × Nat × Tokens) := do
  let (v1,ts) ← numberToken (← need [.word "function",.star,.word "g1",.lp,.rp,.lc,
    .word "return",.lp,.word "yield"] ts)
  let (v2,ts) ← numberToken (← need [.rp,.semi,.rc,.word "function",.star,.word "g2",.lp,.rp,.lc,
    .word "try",.lc,.word "yield"] ts)
  let ts ← delegate (← need [.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "yield",.word "e",
    .semi,.rc,.rc] ts)
  let ts ← take [.word "var",.word "GeneratorObjectPrototype",.eq,.word "Object",.dot,
    .word "getPrototypeOf",.lp,.word "g1",.rp,.dot,.word "prototype",.semi,
    .word "var",.word "GeneratorObjectPrototype_throw",.eq,.word "GeneratorObjectPrototype",
    .dot,.word "throw",.semi] ts
  pure (v1,v2,ts)

def pair (decl : Bool) (v1 v2 : Nat) (ts : Tokens) : Option (Instruction × Tokens) := do
  let ts ← if decl then take [.word "var"] ts else some ts
  let ⟨.word fn,_⟩::ts ← take [.word "inner",.eq] ts | none
  guard (fn == "g1" || fn == "g2")
  let ts ← take [.lp,.rp,.semi] ts
  let ts ← if decl then take [.word "var"] ts else some ts
  let ts ← take [.word "outer",.eq,.word "delegate",.lp,.word "inner",.rp,.semi] ts
  pure (.create (fn == "g2") (if fn = "g2" then v2 else v1),ts)

def direct (ts : Tokens) : Option (Action × Tokens) := do
  let (v,ts) ← numberToken (← take [.word "outer",.dot,.word "throw",.lp] ts)
  pure (.direct v,← take [.rp] ts)

def call (ts : Tokens) : Option (Action × Tokens) := do
  if let some tail := take [.word "outer_throw_42",.lp,.rp] ts then
    pure (.bound,tail)
  else direct ts

def nextProbe (ts : Tokens) : Option (Instruction × Tokens) := do
  let ⟨.word kind,_⟩::ts := ts | none
  guard (kind == "assertIteratorNext" || kind == "assertIteratorDone")
  let (v,ts) ← argument (← take [.lp,.word "outer",.comma] ts)
  pure (.observe .next (.result v (kind == "assertIteratorDone")),← endCheck ts)

def compareResult (ts : Tokens) : Option (Instruction × Tokens) := do
  let (cmd,ts) ← call (← take [.word "assertIteratorResult",.lp] ts)
  let (v,ts) ← argument (← take [.comma] ts)
  let (done,ts) ← AsyncFromSync.booleanToken (← take [.comma] ts)
  pure (.observe cmd (.result v done),← endCheck ts)

def compareValue (ts : Tokens) : Option (Instruction × Tokens) := do
  let (n,ts) ← numberToken (← eqCheck ts)
  let (cmd,ts) ← call (← take [.comma] ts)
  let ts ← take [.dot,.word "value",.rp,.semi] ts
  pure (.observe cmd (.value n),ts)

def compareAbrupt (ts : Tokens) : Option (Instruction × Tokens) := do
  if let some ts := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
      .comma,.word "outer_throw_42",.rp,.semi] ts then
    pure (.observe .bound .protocol,ts)
  else
    let ts ← take [.word "assertThrowsValue",.lp] ts
    let (cmd,ts) ← if let some ts := take [.word "outer_throw_42"] ts then
        some (Action.bound,ts)
      else do
        let (cmd,ts) ← direct (← take [.word "function",.lp,.rp,.lc] ts)
        pure (cmd,← take [.rc] (← finish ts))
    let (n,ts) ← numberToken (← take [.comma] ts)
    pure (.observe cmd (.raised n),← endCheck ts)

end JsProof.Test262.SmDispatch
