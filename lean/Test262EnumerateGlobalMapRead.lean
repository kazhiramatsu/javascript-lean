import Test262EnumerateGlobalMapRun

/-! The same variable must hold each iteration key and its use. No
helper or standard binding may be shadowed by the five var declarations.
Only a dense string literal is accepted as the assertion list. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.EnumerateGlobalMap
open Values
open EnumerateOwnFlag (localName text endAssert)
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)

abbrev lexAll := ProtoRealm.lexAll

def arguments : Nat → Tokens → Option (Program × Tokens)
  | _,⟨.rb,_⟩::rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (s,t) ← text ts
    match t with
    | ⟨.rb,_⟩::rest => return ([s],rest)
    | ⟨.comma,_⟩::more =>
      let (xs,t) ← arguments n more
      return (s::xs,t)
    | _ => none

def parse (ts : Tokens) : Option Program := do
  let (result,t) ← localName (← take [.word "var"] ts)
  let t ← take [.eq,.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "this",.rp,.semi] t
  let (expected,t) ← localName (← take [.word "var"] t)
  let (p,t) ← arguments 48 (← take [.eq,.lb] t)
  guard (!p.isEmpty)
  let (marked,t) ← localName (← take [.semi,.word "var"] t)
  let (x,t) ← localName (← take [.eq,.lc,.rc,.semi,.word "for",.lp,.word "var"] t)
  let t ← take [.word "in",.word result,.rp,.lc,.word marked,.lb,
    .word result,.lb,.word x,.rb,.rb,.eq,.word "true",.semi,.rc] t
  let (y,t) ← localName (← take [.word "for",.lp,.word "var"] t)
  guard ([result,expected,marked,x,y].Nodup)
  let t ← take [.word "in",.word expected,.rp,.lc,.word "assert",.lp,.word marked,.lb,
    .word expected,.lb,.word y,.rb,.rb] t
  let [] ← take [.rc] (← endAssert t) | none
  return p

end JsProof.Test262.EnumerateGlobalMap
