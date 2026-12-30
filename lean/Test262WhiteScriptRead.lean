import Test262WhiteScriptProgram

/-!
Read every statement, including failure bodies. A line terminator between
throw and new is rejected even when the conditional branch is not taken.
The model retains source text for each direct evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteScript
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different fromText)


abbrev lex := WhiteLex.lex

def numberLit : Tokens → Option (Nat × Tokens)
  | ⟨.number n,_,_⟩::ts => some (n,ts)
  | _ => none

def failBranch (appendX : Bool) (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false,_⟩::tail ← take [.rp,.lc,.word "throw"] ts | none
  let (_,t) ← string (← take [.word "Test262Error",.lp] tail)
  let t ← if appendX then take [.plus,.lp,.word "x",.rp] t else some t
  take [.rp,.semi,.rc] t

def declaration (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberLit (← take [.word "var",.word "x",.eq] ts)
  return (n,← take [.semi] t)

def compareX (ts : Tokens) : Option Nat := do
  let (n,t) ← numberLit (← take [.word "if",.lp,.word "x",different] ts)
  let [] ← failBranch true t | none
  return n

def assigned (ts : Tokens) : Option Program := do
  let (n,t) ← declaration ts
  if let some k := compareX t then return .assign n k
  let (k,t) ← numberLit (← take [.word "assert",.dot,.word "sameValue",.lp,.word "x",.comma] t)
  let [] ← take [.rp,.semi] t | none
  return .assign n k

def direct (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← string (← take [.word "eval",.lp] ts)
  return (s,← take [.rp] t)

def comments (ts : Tokens) : Option Program := do
  let (a,t) ← direct ts
  let (n,t) ← declaration (← take [.semi] t)
  let (b,t) ← direct t
  return .empty a b n (← compareX (← take [.semi] t))

def checkedPair (dynamic : Bool) (ts : Tokens) : Option (Pair × Tokens) := do
  let t ← take [.word "if",.lp] ts
  let (a,t) ← if dynamic then direct t else string t
  let (b,t) ← string (← take [different] t)
  return (⟨a,b⟩,← failBranch false t)

def comparisons (dynamic : Bool) (ts : Tokens) : Option Program := do
  let (a,t) ← checkedPair dynamic ts
  if t.isEmpty then return .compare dynamic [a]
  let (b,[]) ← checkedPair dynamic t | none
  return .compare dynamic [a,b]

def syntaxError (ts : Tokens) : Option Program := do
  let (s,t) ← direct (← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",
    .comma,.word "function",.lp,.rp,.lc] ts)
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  return .invalid s

def parse (ts : Tokens) : Option Program :=
  assigned ts <|> comments ts <|> comparisons false ts <|> comparisons true ts <|> syntaxError ts

end JsProof.Test262.WhiteScript
