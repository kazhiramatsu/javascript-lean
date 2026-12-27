import Test262DynamicOptionCoreRead

/-!
Two closed proxy constructors. Keep the actual ownKeys order, descriptor completeness, trap bodies and the synchronous log assertions. Only the message of the proved unreachable Error construction is immaterial. A final semicolon may be inserted at end of file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load.Read
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take sameLine)

def basicStart (ts : Tokens) : Option Tokens :=
  take [.word "var",.word "symbol",.eq,.word "Symbol",.lp,.str [],.rp,.semi,
    .word "var",.word "target",.eq,.lc] ts

def descriptor (enumerable : Bool) : List Lexeme :=
  [.lc,.word "configurable",.colon,.word "true",.comma,.word "enumerable",
    .colon,.word (if enumerable then "true" else "false")]

def filteredSetup (ts : Tokens) : Option Tokens := do
  let t ← take [.lb,.word "symbol",.rb,.colon,.str [],.comma,
    .word "unreported",.colon,.str [],.comma,.word "nonEnumerable",.colon,.str [],
    .rc,.semi,.word "var",.word "descriptors",.eq,.lc,.lb,.word "symbol",.rb,.colon] ts
  let t ← take [.rc,.comma,.word "nonEnumerable",.colon] (← take (descriptor true) t)
  take [.rc,.rc,.semi] (← take (descriptor false) t)

def typeSetup (ts : Tokens) : Option Tokens := do
  let t ← take [.word "type",.colon,.str (ascii "json"),.rc,.semi,.word "var",
    .word "descriptors",.eq,.lc,.word "type",.colon] ts
  take [.rc,.rc,.semi,.word "var",.word "log",.eq,.lb,.rb,.semi] (← take (descriptor true) t)

-- The target passed to Proxy is the inline empty object. The outer
-- variable named target does not supply the proxy's own properties.
def ownKeys (ts : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word "options",.eq,.lc,.word "with",.colon,.word "new",
    .word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "ownKeys",.colon,.word "function",
    .lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  take [.lb] t

def own (ts : Tokens) : Option Tokens := do
  let t ← take [.rc,.comma,.word "getOwnPropertyDescriptor",.lp,.word "target",.comma,
    .word "name",.rp,.lc,.word "return"] ts
  guard (sameLine t)
  return t

def filteredTraps (ts : Tokens) : Option Tokens := do
  let t ← take [.word "symbol",.comma,.str (ascii "nonEnumerable"),.comma,.str (ascii "absent"),
    .rb,.semi,.rc,.comma,.word "get",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine t)
  let ⟨.str _,_⟩ :: t ← take [.word "new",.word "Error",.lp] t | none
  let t ← own (← take [.rp,.semi] t)
  take [.word "descriptors",.lb,.word "name",.rb,.semi,.rc] t

def typeTraps (ts : Tokens) : Option Tokens := do
  let t ← take [.str (ascii "type"),.rb,.semi,.rc,.comma,.word "get",.lp,.word "_",
    .comma,.word "name",.rp,.lc,.word "log",.dot,.word "push",.lp,.word "name",.rp,.semi,
    .word "return"] ts
  guard (sameLine t)
  let t ← own (← take [.str (ascii "json"),.semi] t)
  take [.comma,.word "value",.colon,.str (ascii "json"),.rc,.semi,.rc,.comma]
    (← take (descriptor true) t)

def withProxy (ts : Tokens) : Option (Text × Tokens) := do
  let (path,t) ← prefixCall (← take [.rc,.rp,.rc,.semi] ts)
  return (path,← take [.word "options",.rp] t)

def filtered (ts : Tokens) : Option Program := do
  let (path,t) ← withProxy (← filteredTraps (← ownKeys (← filteredSetup ts)))
  finish .filtered path t

def logged (ts : Tokens) : Option Program := do
  let (path,t) ← withProxy (← typeTraps (← ownKeys (← typeSetup ts)))
  let (n,t) ← observe t
  let start : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp,.word "log"]
  let ⟨.number count,_⟩ :: t ← take [.dot,.word "length",.comma] (← take start t) | none
  let t ← take start (← take [.rp,.semi] t)
  let ⟨.str key,_⟩ :: t ← take [.lb,.number 0,.rb,.comma] t | none
  let [] ← take [.rp,.semi] t <|> take [.rp] t | none
  return ⟨.logging count key,path,n⟩

def proxy (ts : Tokens) : Option Program := do
  let t ← basicStart ts
  filtered t <|> logged t

end JsProof.Test262.DynamicOption.Load.Read
