import Test262ArrayHiddenIndexRun

/-! Explicit array indices only. Both occurrences of the key in the
loop body must be equal. Empty callbacks cannot observe other state. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHiddenIndex
open Values Objects
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (Reader take)
open EnumerateOwnFlag (localName text endAssert)

abbrev lexAll := ProtoRealm.lexAll

def indexText (ts : Tokens) : Option (Nat × Tokens) := do
  let (k,t) ← text ts
  let i ← (Key.string k).arrayIndex
  guard (i < 65536 && decide (Assign.indexKey i = Key.string k))
  return (i,t)

def flag : Reader Bool
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def enumeration : Reader (Option Bool)
  | ⟨.comma,_⟩::t => do
    let (e,t) ← flag (← take [.word "enumerable",.colon] t)
    return (some e,t)
  | t => some (none,t)

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  let (i,t) ← indexText (← take [.eq,.lb,.rb,.semi,.word "Object",.dot,.word "defineProperties",
    .lp,.word x,.comma,.lc] t)
  let (c,t) ← flag (← take [.colon,.lc,.word "set",.colon,.word "function",.lp,.rp,.lc,.rc,
    .comma,.word "get",.colon,.word "function",.lp,.rp,.lc,.rc,.comma,
    .word "configurable",.colon] t)
  let (e,t) ← enumeration t
  let (k,t) ← localName (← take [.rc,.rc,.rp,.semi,.word "for",.lp,.word "var"] t)
  guard (x != k)
  let (q,t) ← text (← take [.word "in",.word x,.rp,.lc,.word "assert",.dot,.word "sameValue",
    .lp,.word k,.same] t)
  let t ← take [.both,.word x,.dot,.word "hasOwnProperty",.lp,.str q,.rp,.comma,.word "false"] t
  let [] ← take [.rc] (← endAssert t) | none
  return ⟨i,e,c,q⟩

end JsProof.Test262.ArrayHiddenIndex
