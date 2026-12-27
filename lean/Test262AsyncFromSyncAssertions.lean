import Test262AsyncFromSyncIterator

/-!
Only messages made from literals and the in-scope projection are
accepted. The callback contracts include the actual arguments, comparison
order and both notification arms. A successful catch does not stand in
for a skipped comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
open JsProof.Test262.Runtime (Lexeme)

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def resultValue : List Lexeme := [.word "result",.dot,.word "value"]

def ownCheck (key : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "assert",.lp,.word "Object",.dot,.word "prototype",.dot,
    .word "hasOwnProperty",.dot,.word "call",.lp,.word "result",.comma,
    .str ((bytes key).map Char.toNat),.rp] ts
  assertionEnd [] ts

def shapeChecks (ts : Tokens) : Option Tokens := do
  let ts ← ownCheck "done" (← ownCheck "value" ts)
  let ts ← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "result",.rp,.comma,.word "Object",.dot,.word "prototype"]) ts
  assertionEnd [] ts

def bindingValue (val : Option Payload) : Tokens → Option (Payload × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "val",_⟩ :: ts => do pure (← val,ts)
  | ⟨.number n,_⟩ :: ts => some (.num n,ts)
  | _ => none

def fulfilled (val : Option Payload) (ts : Tokens) : Option (Expect × Tokens) := do
  match take [.word "assert",.lp] ts with
  | some _ => pure (.shape,← shapeChecks ts)
  | none =>
    let (completed,ts) ← match take (same ++ [.word "result",.dot,.word "done",.comma,
        .word "true"]) ts with
      | some ts => pure (true,← assertionEnd [] ts)
      | none => pure (false,ts)
    let ts ← take (same ++ resultValue ++ [.comma]) ts
    let (v,ts) ← bindingValue val ts
    pure (if completed then .completed v else .value v,← assertionEnd resultValue ts)

def rejectedChecks (hasError : Bool) (ts : Tokens) : Option (Expect × Tokens) := do
  match take (same ++ [.word "err",.comma,.word "thrownError"]) ts with
  | some ts =>
    guard hasError
    pure (.saved,← assertionEnd [.word "err"] ts)
  | none =>
    let ts ← take [.word "let",.word "typeerror",.eq,.word "err",
      .word "instanceof",.word "TypeError"] ts
    let ts ← take [.word "assert",.lp,.word "typeerror"] (← finish ts)
    pure (.typeError,← assertionEnd [.word "err"] ts)

def notifyTail (ts : Tokens) : Option Tokens := do
  finish (← take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp] ts)

def rescueTail (ts : Tokens) : Option Tokens := do
  finish (← take [.dot,.word "catch",.lp,.word "$DONE",.rp] ts)

def activeThen : List Lexeme :=
  [.dot,.word "then",.lp,.word "function",.lp,.word "result",.rp,.lc]

def again (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "iter",.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,
    .lp,.lc,.word "done",.comma,.word "value",.rc,.rp] ts
  let ts ← take [.arrow,.lc] (← tight ts)
  let ts ← assertionEnd [] (← take (same ++ [.word "done",.comma,.word "true"]) ts)
  let ts ← assertionEnd [] (← take (same ++ [.word "value",.comma,.word "undefined"]) ts)
  notifyTail (← take [.rc,.rp] ts)

def readHandler (hasError : Bool) (val : Option Payload) (nested : Bool)
    (ts : Tokens) : Option (Expect × Tokens) := do
  let ts ← take activeThen ts
  let (test,ts) ← match take [.word "throw"] ts with
    | some _ =>
      let ts ← endFunction (← throwTest resultValue ts)
      let ts ← take [.comma,.word "function",.lp,.word "err",.rp,.lc] ts
      rejectedChecks hasError ts
    | none => fulfilled val ts
  let ts ← if nested then again ts else pure ts
  pure (test,← take [.rc,.rp] ts)

end JsProof.Test262.AsyncFromSync
