import Test262JumpGroupProgram
import Test262ClassicForLabelRead

/-!
Recognize distinct active labels before selecting a nested loop. Jump targets are resolved syntactically against the intended loop or its enclosing label set. Per-header limits above 128 are outside this reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken tight)
open TryLoop (receives)

def lex := ClassicForLabel.lex

def known (label : String) : Bool :=
  receives label ["a","b","c","d"]

def prefixes (outer : List String) : Nat → List String → Tokens → Option (List String × Tokens)
  | 0,_,_ => none
  | n+1,ls,⟨.word name,_⟩ :: ⟨.colon,_⟩ :: rest => do
    guard (known name && !receives name ls && !receives name outer)
    prefixes outer n (ls ++ [name]) rest
  | _+1,ls,rest => do
    guard (!ls.isEmpty)
    pure (ls,rest)

def labels (outside : List String) := prefixes outside 5 []

def jump (word : String) (allowed : List String) (ts : Tokens) :
    Option (String × Tokens) := do
  let ts ← take [.word word] ts
  let ⟨.word name,_⟩ :: rest ← tight ts | none
  guard (receives name allowed)
  pure (name,← take [.semi] rest)

def errorTail (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ts ← take [.word "throw"] ts
  let (message,rest) ← textToken (← take [.word "new",.word "Test262Error",.lp] (← tight ts))
  pure (message,← take [.rp,.semi,.rc] rest)

def incrementStmt (name : String) (ts : Tokens) := do
  let ts ← take [.word name] ts
  take [.increment,.semi] (← tight ts)

def common (ls : List String) (ts : Tokens) : Option (String × Values.Text × Tokens) := do
  let (target,ts) ← jump "continue" ls (← incrementStmt "count" ts)
  let (msg,ts) ← errorTail ts
  pure (target,msg,ts)

def guardAt (name : String) (value : Nat) (ls : List String) (ts : Tokens) := do
  let ts ← take [.word "if",.lp,.word name,.word "==",.number value,.rp] ts
  jump "continue" ls ts

def limit (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,rest) ← numberToken ts
  guard (n ≤ 128)
  pure (n,rest)

def header (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word name,.eq,.number 0,.semi,.word name,.word "<"] ts
  let (n,ts) ← limit ts
  let ts ← take [.semi,.word name] ts
  pure (n,← take [.increment,.rp,.lc] (← tight ts))

def subloop (outer : List String) (ts : Tokens) : Option (Numeric × Tokens) := do
  let (ls,ts) ← labels outer ts
  let ts ← take [.word "for",.lp] ts
  if let some rest := take [.semi,.semi,.rp,.lc] ts then
    let (a,rest) ← guardAt "i" 0 outer (← incrementStmt "count" rest)
    let (b,rest) ← guardAt "i" 1 outer rest
    let (q,rest) ← jump "break" outer rest
    pure (.nested ls (.cross a b q),← take [.rc,.rc] rest)
  else
    let (n,ts) ← header "j" (← take [.word "var"] ts)
    let (out,ts) ← guardAt "j" 1 outer (← incrementStmt "count" ts)
    let (inside,ts) ← jump "continue" ls ts
    let (message,ts) ← errorTail ts
    pure (.nested ls (.pair n out inside message),← take [.rc] ts)

def forLoop (ls : List String) (ts : Tokens) : Option (Job × Tokens) := do
  let ts ← take [.word "for",.lp] ts
  if let some rest := take [.word "var",.word "key",.word "in",.lc,
      .word "x",.colon,.number 0,.comma,.word "y",.colon,.number 0,.comma,
      .word "z",.colon,.number 0,.rc,.rp,.lc] ts then
    let (target,msg,rest) ← common ls rest
    pure (.keys target msg,rest)
  else if let some rest := take [.word "var",.word "value",.word "of",
      .lb,.number 0,.comma,.number 0,.comma,.number 0,.rb,.rp,.lc] ts then
    let (target,msg,rest) ← common ls rest
    pure (.values target msg,rest)
  else
    let (n,ts) ← header "i" ts
    if let some (target,msg,rest) := common ls ts then
      pure (.numeric (.direct .classic target msg) n,rest)
    else
      let (kind,ts) ← subloop ls ts
      pure (.numeric kind n,ts)

def whileHeader (ts : Tokens) := do
  limit (← take [.word "while",.lp,.word "i",.word "<"] ts)

def whileLoop (ls : List String) (ts : Tokens) : Option (Job × Tokens) := do
  if let some rest := take [.word "do",.lc] ts then
    let (target,msg,rest) ← common ls (← incrementStmt "i" rest)
    let (n,rest) ← whileHeader rest
    pure (.numeric (.direct .post target msg) n,← take [.rp,.semi] rest)
  else
    let (n,rest) ← whileHeader ts
    let (target,msg,rest) ← common ls (← incrementStmt "i" (← take [.rp,.lc] rest))
    pure (.numeric (.direct .pre target msg) n,rest)

end JsProof.Test262.JumpGroup
