import Test262DateInheritedPropertyRun

/-! No access to the Date value or the host clock. The assigned
intrinsic field, inherited descriptor and cleaned field must match. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DateInheritedProperty
open JsProof.Test262.Runtime (Tokens Lexeme)
open EnumerateOwnFlag (localName text)
open ProtoRealm.Read (take)

abbrev lexAll := ProtoRealm.lexAll

def target : List Lexeme := [.word "Date",.dot,.word "prototype",.dot,.word "writable"]

def parse (ts : Tokens) : Option Program := do
  let (x,t) ← localName (← take [.word "var"] ts)
  let (b,t) ← ArrayHiddenIndex.flag (← take ([Lexeme.eq,.lc,.rc,.semi,.word "try",.lc] ++ target ++ [.eq]) t)
  let (y,t) ← localName (← take [.semi,.word "var"] t)
  guard (x != y && x != "verifyProperty" && y != "verifyProperty")
  let (k,t) ← text (← take [.eq,.word "new",.word "Date",.lp,.rp,.semi,.word "Object",.dot,
    .word "defineProperty",.lp,.word x,.comma] t)
  let (e,t) ← ArrayHiddenIndex.flag (← take [.comma,.word y,.rp,.semi,.word "verifyProperty",.lp,.word x,
    .comma,.str k,.comma,.lc,.word "writable",.colon] t)
  let t := match t with
    | ⟨.comma,_⟩::t => t
    | t => t
  let [] ← take ([Lexeme.rc,.rp,.semi,.rc,.word "finally",.lc,.word "delete"] ++ target ++
    [.semi,.rc]) t | none
  return ⟨k,b,e⟩

end JsProof.Test262.DateInheritedProperty
