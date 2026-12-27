import Test262AsyncFactorySyntax
import Test262AsyncConstructRealmRead

/-!
The well-known object helper, the absent global and the one-realm
constructor client each consume a complete script. Realm transfer keeps
the exact dynamic eval string and separate empty constructor arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take textToken assertionEnd activeThen same finish)
open AsyncConstruct.Foreign (Sample getProtoHead targetBinding setPrototype
  realm replacement closeConstruct observedBase)
abbrev Tokens := AsyncConstruct.Tokens
abbrev lexAll := AsyncConstruct.lexAll

def missing (ts : Tokens) : Option Program := do
  let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "AsyncFunction"] ts
  let [] ← assertionEnd [] (← AsyncFromSync.endFunction ts) | none
  pure .missing

def intrinsic (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "AsyncFunction",.eq,.word "getWellKnownIntrinsicObject",
    .lp,.str ((bytes "%AsyncFunction%").map Char.toNat),.rp] ts
  let ts ← take (same ++ [.word "isConstructor",.lp,.word "AsyncFunction",.rp,.comma,
    .word "true"]) (← finish ts)
  let [] ← finish (← take [.word "new",.word "AsyncFunction",.lp,.rp] (← assertionEnd [] ts)) | none
  pure .intrinsic

def emptyFunction (ts : Tokens) : Option Tokens := do
  take [.word "function",.lp,.rp,.lc,.rc] (← AsyncFromSync.start "async" ts)

def crossCases : Nat → Tokens → Option (List Sample)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← replacement (← take setPrototype ts)
    let ts ← closeConstruct (← take (AsyncConstruct.Foreign.beginConstruct "AsyncFunction")
      (← finish ts))
    let ts ← observedBase "OtherAsyncFunction" ts
    pure (v :: (← crossCases n ts))

def other (ts : Tokens) : Option Program := do
  let tail := [.rp,.dot,.word "constructor"]
  let ts ← take ([.word "var",.word "AsyncFunction",.eq] ++ getProtoHead) ts
  let ts ← realm "other" (← finish (← take tail (← emptyFunction ts)))
  let ts ← take ([.word "var",.word "OtherAsyncFunction",.eq] ++ getProtoHead ++
    [.word "other",.dot,.word "eval",.lp]) ts
  let (src,ts) ← textToken ts
  let body ← take [.lp,.number 0,.comma] (← AsyncConstruct.tokenize src)
  let [] ← take [.rp] (← emptyFunction body) | none
  let ts ← targetBinding "other" (← finish (← take (.rp :: tail) ts))
  let ts ← finish (← take [.word "var",.word "fn"] ts)
  let tests ← crossCases 12 ts
  guard (!tests.isEmpty)
  pure (.realm tests)

def convert : Tokens → Option GeneratorMeta.Tokens
  | [] => some []
  | ⟨token,line⟩::ts => do
    pure (⟨← GeneratorMeta.kind token,line⟩ :: (← convert ts))

def actions (ts : Tokens) : Option Program := do
  pure (.commands (← commands 32 true (← convert ts)))

def parse (ts : Tokens) : Option Program :=
  missing ts <|> intrinsic ts <|> other ts <|> actions ts

end JsProof.Test262.AsyncFactory
