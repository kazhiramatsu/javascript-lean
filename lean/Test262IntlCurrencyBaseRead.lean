import Test262IntlCurrencyBaseSyntax

/-!
Every visit is required exactly once at its prescribed position. Expected uppercase is derived from the input expression. Non-currency styles must return undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCurrencyBase
open Values Objects


open PromiseMethod (take)
open IntlNumeral.Read (Words)
open IntlNumberUnit.Read (q)
namespace Read
def expected (extended style : Bool) : Words :=
  let value : Words := if style then
    [.word "value",.dot,.word "toString",.lp,.rp,.dot,.word "toUpperCase",.lp,.rp]
    else [.word "undefined"]
  let msg := "Incorrect resolved currency with " ++
    (if extended then "-u-cu- and " else "") ++
    (if style then "" else "non-") ++ "currency style."
  [.word "format",.eq] ++ build extended style true ++
    [.word "actual",.eq,.word "format",.dot,.word "resolvedOptions",.lp,.rp,.dot,
      .word "currency",.semi,.word "expected",.eq] ++ value ++
    [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "actual",.comma,
      .word "expected",.comma,q msg,.rp,.semi]

def loop (name : String) : Words :=
  [.word name,.dot,.word "forEach",.lp,.word "function",.lp,.word "value",.rp,.lc]

def values (ts : Tokens) : Option Program := do
  let (valid,t) ← array "validValues" ts
  let (invalid,t) ← array "invalidValues" t
  let t ← take source t
  let t ← take (loop "validValues" ++ [.word "var",.word "format",.comma,.word "actual",
    .comma,.word "expected",.semi]) t
  let t ← take (expected false true) t
  let t ← take (expected false false) t
  let t ← take (expected true true) t
  let t ← take (expected true false) t
  let t ← take ([.rc,.rp,.semi] ++ loop "invalidValues") t
  let t ← raised false true true t
  let t ← raised false false true t
  let t ← raised true true true t
  let t ← raised true false true t
  let [] ← take [.rc,.rp,.semi] t | none
  return .values valid invalid
end Read

def parse (ts : Tokens) : Option Program := Read.missing ts <|> Read.values ts
end JsProof.Test262.IntlCurrencyBase
