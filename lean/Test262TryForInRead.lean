import Test262TryForInCheck
import Test262TryLoopRead
import Test262ThrowArrayRead

/-!
Parse the same indexed array initialization as the throw profile. No body operation may change the array, prototype links or descriptors. Shared statement parsing preserves transfer and ASI restrictions inside the body and outer handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryForIn
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take tight textToken)
open TryLoop (Reader)

abbrev lex := TryLoop.lex

def triggering : Reader Suite := fun ts => do
  let ts ← take [.lc,.word "if",.lp,.word "mycars",.lb,.word "x",.rb,.same] ts
  let (target,ts) ← textToken ts
  let (value,ts) ← textToken (← tight (← take [.rp,.word "throw"] ts))
  pure (.trigger target value,← take [.semi,.rc] ts)

def iteration : Reader Suite := fun ts => do
  let ts ← take [.word "for",.lp,.word "x",.word "in",.word "mycars",.rp] ts
  if let some body := triggering ts then pure body
  else
    let (p,ts) ← TryLoop.block (TryLoop.read 9 true) ts
    pure (.statements p,ts)

def wrapped : Reader Command := fun ts => do
  let (b,ts) ← iteration (← take [.word "try",.lc] ts)
  let (k,ts) ← TryLoop.name (← take [.rc,.word "catch",.lp] ts)
  let param ← TryLoop.localParameter k
  let (h,ts) ← TryLoop.block (TryLoop.read 9 false) (← take [.rp] ts)
  pure (.wrapped b param h,ts)

def single : Reader Command := fun ts => do
  if let some (b,tail) := iteration ts then pure (.plain b,tail)
  else if let some body := wrapped ts then pure body
  else
    let (p,ts) ← TryLoop.read 9 false ts
    pure (.basic p,ts)

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,ts) ← single ts
    pure (c :: (← commands n ts))

def parse (ts : Tokens) : Option Program := do
  let (xs,ts) ← ThrowArray.declared "mycars" (← take [.word "var",.word "x",.semi] ts)
  pure ⟨xs,← commands 64 ts⟩

end JsProof.Test262.TryForIn
