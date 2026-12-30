import Test262SmIterationGcRead

/-!
The source grammar distinguishes regular factory calls, generator declarations, GeneratorFunction and new GeneratorFunction, and fixes the four simple formals. All supplied arguments, index writes and result vectors are read from tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmIterationGc
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V Store key num str flag ascii unpack repack)
open GeneratorControl (Flow Trace drive Exit injected)
open YieldDelegate (Request)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open SmGeneratorSyntax (directive)

def formalNames := take [.lp,.word "a",.comma,.word "b",.comma,.word "c",.comma,.word "d",.rp,.lc]

def yieldFormal (x : String) (ts : Tokens) := do stmt [.word x] (← afterWord "yield" ts)
def yieldAll (ts : Tokens) := do
  yieldFormal "d" (← yieldFormal "c" (← yieldFormal "b" (← yieldFormal "a" ts)))

def applied (ts : Tokens) : Option (List V × Tokens) := do
  let (vs,t) ← values .rp 10 (← take [.rc,.rp,.lp] ts)
  pure (vs,← AsyncFromSync.finish t)

def update (i : Nat) (ts : Tokens) : Option (V × Tokens) := do
  oneOperand (← take [.word "arguments",.lb,.number i,.rb,.eq] ts)

def literalCall (ts : Tokens) : Option (Factory × Tokens) := do
  let t ← take [.lp,.word "function"] ts
  if let some t := take [.star] t then
    let t ← formalNames t
    if let some t := take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",lt,
        .word "arguments",.dot,.word "length",.semi,.word "i"] t then
      let t ← stmt [.word "arguments",.lb,.word "i",.rb] (← afterWord "yield" (← increment t))
      let (vs,t) ← applied (← take [.rc] t)
      return (.arguments vs,t)
    let (strict,t) := match stmt [directive] t with
      | none => (false,t)
      | some rest => (true,rest)
    if let some (a,t) := update 0 t then
      let (b,t) ← update 1 t
      let (c,t) ← update 2 t
      let (d,t) ← update 3 t
      let (vs,t) ← applied (← yieldAll t)
      return (.parameters strict vs [a,b,c,d],t)
    let (vs,t) ← applied (← yieldAll t)
    return (.parameters strict vs [],t)
  let t ← take [.lp,.word "function",.star,.lp,.rp,.lc] (← afterWord "return" (← formalNames t))
  let t ← stmt [.rc,.rp,.lp,.rp] (← yieldAll t)
  let (vs,t) ← applied t
  pure (.captured vs,t)

def thisRead (name : String) (ts : Tokens) := do
  stmt [.word "this",.dot,.word name] (← afterWord "yield" ts)

def member (ts : Tokens) : Option (Factory × Tokens) := do
  if let some t := take [.word "function",.star,.word "g",.lp,.rp,.lc] ts then
    let t ← thisRead "y" (← thisRead "x" t)
    let (x,t) ← scalar (← take [.rc,.word "var",.word "o",.eq,.lc,.word "start",.colon,.word "g",
      .comma,.word "x",.colon] t)
    let (y,t) ← scalar (← take [.comma,.word "y",.colon] t)
    let t ← afterWord "return" (← stmt [.rc] t)
    pure (.receiver x y,← stmt [.word "o",.dot,.word "start",.lp,.rp] t)
  else
    let (x,t) ← scalar (← take [.lp,.lc,.word "x",.colon] (← afterWord "return" ts))
    let t ← take [.comma,.word "g",.colon,.word "function",.star,.lp,.word "a",.rp,.lc] t
    let (v,t) ← scalar (← take [.rc,.rc,.rp,.dot,.word "g",.lp] (← thisRead "x" t))
    pure (.method x v,← endCall t)

def fromString (ts : Tokens) : Option (Source × Tokens) := do
  let t ← take [.word "GeneratorFunction",.lp] (← afterWord "return" ts)
  let (p,t) ← textToken t
  let (q,t) ← textToken (← take [.comma] t)
  let (body,t) ← textToken (← take [.comma] t)
  let (x,t) ← numberToken (← take [.rp,.lp] t)
  let (y,t) ← numberToken (← take [.comma] t)
  pure (.dynamic false [p,q,body] (some (x,y)),← endCall t)

def ordinary (ts : Tokens) : Option (Source × Tokens) := do
  if let some (f,t) := member ts then return (.factory f,t)
  let t ← afterWord "return" ts
  if let some (f,t) := literalCall t then return (.factory f,t)
  fromString ts

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some t := take [.word "function",.star] ts then
    let (d,t) ← direct (← take [.lp,.rp,.lc] (← funName t))
    return (.direct d,← take [.rc] t)
  if let some t := take [.word "function"] ts then
    let t := (funName t).getD t
    let (f,t) ← ordinary (← take [.lp,.rp,.lc] t)
    return (f,← take [.rc] t)
  let (construct,t) := match take [.word "new"] ts with
    | some t => (true,t)
    | none => (false,ts)
  let t ← take [.word "GeneratorFunction",.lp] t
  if let some t := take [.rp] t then return (.dynamic construct [] none,t)
  let (s,t) ← textToken t
  pure (.dynamic construct [s] none,← take [.rp] t)

def row (ts : Tokens) : Option (Row × Tokens) := do
  let (f,t) ← source (← take [.word "TestGenerator",.lp] ts)
  let (first,t) ← values .rb 24 (← take [.comma,.lb] t)
  let (sent,t) ← textToken (← take [.comma] t)
  let (second,t) ← values .rb 24 (← take [.comma,.lb] t)
  pure (⟨f,first,text sent,second⟩,← endCall t)

end JsProof.Test262.SmIterationGc
