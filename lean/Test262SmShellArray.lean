import Test262SmShellRead

/-!
Read wrapped and ordinary arrays separately with one log shared between the phases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmShell
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take finish numberToken textToken)
open SmDelegate (need delegate eqCheck endCheck terminal produced)

def wrapper (ts : Tokens) : Option Tokens := do
  let ts ← need [.word "var",.word "log",.eq,.str [],.semi,
    .word "function",.word "IteratorWrapper",.lp,.word "iterator",.rp,.lc,
    .word "return",.lc,.word "next",.colon,.word "function",.lp,.word "val",.rp,.lc,
    .word "log",.addEq,.str [110],.semi,.word "return",.word "iterator",.dot,.word "next",.lp,
    .word "val",.rp,.semi,.rc,.comma] ts
  let ts ← need [.word "throw",.colon,.word "function",.lp,.word "exn",.rp,.lc,
    .word "log",.addEq,.str [116],.semi,.word "return",.word "iterator",.dot,.word "throw",.lp,
    .word "exn",.rp,.semi,.rc,.rc,.semi,.rc] ts
  let ts ← need [.word "function",.word "IterableWrapper",.lp,.word "iterable",.rp,.lc,
    .word "var",.word "ret",.eq,.lc,.rc,.semi,
    .word "ret",.lb,.word "Symbol",.dot,.word "iterator",.rb,.eq,.word "function",.lp,.rp,.lc,
    .word "log",.addEq,.str [105],.semi,.word "return",.word "IteratorWrapper",.lp,.word "iterable",
    .lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.rp,.semi,.rc] ts
  let ts ← need [.word "return",.word "ret",.semi,.rc] (← finish ts)
  delegate ts

def values : Nat → Read (List Nat)
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← numberToken ts
    if let some endList := take [.rb] ts then pure ([v],endList)
    else
      let (vs,ts) ← values n (← take [.comma] ts)
      pure (v::vs,ts)

def arrayChecks (wrapped : Bool) (ts : Tokens) : Option (Program × Tokens) := do
  let ts ← if wrapped then take [.word "var"] ts else some ts
  let ts ← take [.word "iter",.eq,.word "delegate",.lp] ts
  let ts ← if wrapped then take [.word "IterableWrapper",.lp] ts else some ts
  let (items,ts) ← values 64 (← take [.lb] ts)
  let ts ← if wrapped then take [.rp] ts else some ts
  let (qs,ts) ← sequence (helper (fun x => if x = "iter" then some .primary else none)) 65
    (← endCheck ts)
  guard (!qs.isEmpty)
  let (expected,ts) ← SmDelegate.logCheck ts
  pure (.create (.array wrapped items) .base :: (qs ++ [.saw expected]),ts)

def arrays (ts : Tokens) : Option Program := do
  let (first,ts) ← arrayChecks true (← wrapper ts)
  let (last,[]) ← arrayChecks false ts | none
  pure (first ++ last)

def parse (ts : Tokens) : Option Program := do
  if let some after := counter ts then shared after <|> patch after else arrays ts

end JsProof.Test262.SmShell
