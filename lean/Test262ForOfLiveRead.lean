import Test262ForOfLiveSyntax

/-!
Parse both the body assertions and the observation after natural
exhaustion. Any reshuffling of expected fields, extra shift, undeclared
name or unchecked suffix is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)

def access (name : String) : Option Nat → List Lexeme
  | none => [.word name]
  | some i => [.word name,.lb,.number i,.rb]

def assertionHead (i : Option Nat) :=
  Completions.same ++ access "x" i ++ [.comma]

def readField (obj : Bool) (i : Option Nat) (ts : Tokens) : Option (Atom × Tokens) := do
  let (v,ts) ← atom obj (← take (assertionHead i) ts)
  pure (v,← take [.rp,.semi] ts)

def constant (k : Kind) (obj : Bool) (ts : Tokens) : Option (Sample × Tokens) := do
  if k = .map then
    let (key,ts) ← readField obj (some 0) ts
    let (v,ts) ← readField obj (some 1) ts
    pure (.pair key v,ts)
  else
    let (v,ts) ← readField obj none ts
    pure (.one v,ts)

def queuedField (i : Option Nat) :=
  take (assertionHead i ++ access "first" i ++ [.rp,.semi])

def shift : List String → Tokens → Option Tokens
  | [],_ => none
  | [x],ts => take [.word x,.eq,.word "null",.semi] ts
  | x::y::ids,ts => do
    let ts ← take [.word x,.eq,.word y,.semi] ts
    shift (y::ids) ts

def assertions (k : Kind) (obj : Bool) (samples : List Sample) (ts : Tokens) :
    Option (Goal × Tokens) := do
  if samples.isEmpty then
    let (x,ts) ← constant k obj ts
    pure (.direct x,ts)
  else
    let ts ← if k = .map then do
      queuedField (some 1) (← queuedField (some 0) ts)
    else queuedField none ts
    let ts ← shift (positions.take samples.length) ts
    pure (.queue samples,ts)

def bodyEdits (k : Kind) (obj hasQueue : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  if let some tail := take [.word "if",.lp,.word "first",different,.word "null",.rp,.lc] ts then
    guard hasQueue
    let (es,ts) ← messages k obj 32 tail
    pure (⟨true,es⟩,← take [.rc] ts)
  else
    let (es,ts) ← messages k obj 32 ts
    pure (⟨false,es⟩,ts)

def read (ts : Tokens) : Option Program := do
  let (literal,obj,ts) ← start ts
  let k := literal.kind
  let ts ← initializeVar "iterationCount" (.number 0) ts
  let (samples,ts) ← declarations k obj positions ts
  let (setup,ts) ← messages k obj 32 ts
  let ts ← head "x" k.name ts
  let (expected,ts) ← assertions k obj samples ts
  let (body,ts) ← bodyEdits k obj (!samples.isEmpty) ts
  let ts ← addOne "iterationCount" ts
  let (n,[]) ← assertion "iterationCount" (← take [.rc] ts) | none
  guard (0 < n && n ≤ 32)
  pure ⟨literal,setup,expected,body,n⟩

end JsProof.Test262.ForOf.Live
