import Test262IntlSupportedDefaultSyntax

/-!
The two descriptor helpers differ on configurable. Check both
definitions, the length test on every iteration and the final call
with the string key. A line break before postfix ++ is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedDefault
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open IntlSupportedLists.Read (helper invoke close size format)
open IntlConstruction.Read (assertion ascii)
open PromiseMethod (take message)
namespace Read
def flag (name value : String) := assertion ++ [.word "desc",.dot,.word name,.comma,.word value]

def property (name allowed : String) (ts : Tokens) : Option Tokens := do
  let t ← take ([.word "function",.word name,.lp,.word "obj",.comma,.word "property",.rp,.lc,
    .word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "obj",.comma,.word "property",.rp,.semi] ++ flag "writable" "true") ts
  let t ← take (flag "configurable" allowed) (← format t "property")
  take [.rc] (← format t "property")

def properties (ts : Tokens) : Option Program := do
  let t ← property "testLengthProperty" "false" (← property "testNormalProperty" "true" ts)
  let t ← take (helper ++ locale ++ invoke "supported" [.lb,.word "defaultLocale",.rb] ++
    [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp,.word "supported",.rp]) t
  let t ← take ([.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "#lt"]
    ++ size "supported" ++ [.semi,.word "i"]) (← message t)
  let ⟨.increment,false⟩::t := t | none
  let [] ← take ([.rp,.lc,.word "testNormalProperty",.lp,.word "supported",.comma,.word "i",
    .rp,.semi,.rc,.word "testLengthProperty",.lp,.word "supported",.comma,.str (ascii "length"),
    .rp,.semi] ++ close) t | none
  return .properties
end Read

def parse (ts : Tokens) : Option Program := do
  if let ⟨.word "function",_⟩::_ := ts then return ← Read.properties ts
  if let ⟨.word "taintArray",_⟩::_ := ts then
    let t ← take ([.word "taintArray",.lp,.rp,.semi] ++ helper) ts
    if let ⟨.lb,_⟩::_ := t then return ← Read.tainted t
    return ← Read.duplicate true t
  Read.duplicate false (← take helper ts)
end JsProof.Test262.IntlSupportedDefault
