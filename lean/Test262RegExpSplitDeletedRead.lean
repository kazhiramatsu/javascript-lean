import Test262RegExpSplitDeletedRun

/-! Keep the arrow token contiguous and the two ordinary member
accesses distinct. No additional statements or argument evaluation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitDeleted
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
abbrev lexAll := RegExpArrowScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "delete" :: .word "RegExp" :: .dot :: .word "prototype" :: .dot ::
    .word "flags" :: .semi :: .word "assert" :: .dot :: .word "throws" :: .lp ::
    .word expected :: .comma :: .lp :: .rp :: .word "=>" :: ts := ts.map Lex.Token.kind | none
  let [.text s,.dot,.word "split",.lp,.word raw,.rp,.rp,.semi] := ts | none
  let p ← RegExpModifier.spelling raw
  guard (RegExpLiveCursor.simple p.pattern && (p.code == [] || p.code == [103]))
  guard (expected == "SyntaxError" || expected == "TypeError")
  return ⟨⟨p.pattern,p.code == [103],false⟩,s,expected == "SyntaxError"⟩

end JsProof.Test262.RegExpSplitDeleted
