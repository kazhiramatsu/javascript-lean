import Test262PromiseMethodLex
import ObjectIntlOptions

/-!
Read ordinary getter descriptors, including throw's forbidden line break, and both identity assertions. No property spelling is case-folded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayExtra
open Values Objects


open Intl.Options (ascii)
open PromiseMethod (take sameLine)
abbrev Program := List Text
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

namespace Read
abbrev Words := List Runtime.Lexeme
def start : Words := [.word "var",.word "options",.eq,.lc,.word "type",.colon,
  .str (ascii "language"),.rc,.semi]

def add (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str name,_⟩::t ← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "options",.comma] ts | none
  let t ← take [.comma,.lc,.word "get",.lp,.rp,.lc,.word "throw"] t
  guard (sameLine t)
  return (name,← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.rp,.semi] t)

def extras : Nat → Tokens → Option (Program × Tokens)
  | _,⟨.word "var",line⟩::rest => some ([],⟨.word "var",line⟩::rest)
  | 0,_ => none
  | fuel+1,ts => do
    let (x,t) ← add ts
    let (xs,t) ← extras fuel t
    return (x::xs,t)

def last : Words :=
  [.word "var",.word "obj",.eq,.word "new",.word "Intl",.dot,.word "DisplayNames",.lp,
    .str (ascii "en"),.comma,.word "options",.rp,.semi,
    .word "assert",.lp,.word "obj",.word "instanceof",.word "Intl",.dot,.word "DisplayNames",.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "obj",.rp,.comma,.word "Intl",.dot,.word "DisplayNames",.dot,.word "prototype",.rp,.semi]
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take Read.start ts
  let (keys,rest) ← Read.extras t.length t
  guard (!keys.isEmpty)
  let [] ← take Read.last rest | none
  return keys
end JsProof.Test262.IntlDisplayExtra
