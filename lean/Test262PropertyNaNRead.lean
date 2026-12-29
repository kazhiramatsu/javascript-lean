import Test262PropertyNaNRun
import Test262PropertyNaNScan

/-! Complete nested-loop scripts. Inner and outer array indices
are different bindings and read in a fixed order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.PropertyNaN
open KeyedTable.Read (take word)

def loop (x : String) := take [.word "for",.lp,.word "var",.word x,.eq,.decimal 0,
  .semi,.word x,.word "<",.word "len",.semi,.word "++",.word x,.rp,.lc]

def objectDecl (x : String) := take [.word "var",.word x,.eq,.lc,.rc,.semi]

def value (x : String) := take [.word "NaNs",.lb,.word x,.rb]

def assign (x : String) (ts : Tokens) : Option Tokens := do
  take [.semi] (← value x (← take [.word "a",.dot,.word "prop",.eq] ts))

def descriptor (x : String) (first : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "a",.comma,
    .str propName,.comma,.lc,.word "value",.colon] t
  let t ← value x t
  let t ← if first then take [.comma,.word "configurable",.colon,.word "true"] t else some t
  take [.rc,.rp,.semi] ((take [.comma] t).getD t)
where propName := [112,114,111,112]

def path (t : Tokens) : Option (Path × Tokens) := do
  if let some t := objectDecl "b" t then
    return (.define,← descriptor "jdx" false (← descriptor "idx" true t))
  return (.assign,← assign "jdx" (← assign "idx" t))

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "len",.eq,.word "NaNs",.dot,.word "length",.semi] ts
  let (p,t) ← path (← objectDecl "a" (← loop "jdx" (← loop "idx" t)))
  let (cmp,t) ← word (← take [.word "assert",.lp,.word "a",.dot,.word "prop"] t)
  guard (cmp == "!==" || cmp == "===")
  let t ← take [.word "a",.dot,.word "prop",.comma,.word "<index-template>"] t
  let [] ← take [.rp,.semi,.rc,.rc] t | none
  return ⟨p,cmp == "!=="⟩

end JsProof.Test262.PropertyNaN
