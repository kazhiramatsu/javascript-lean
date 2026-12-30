import Test262RegExpSplitBorrowedRun

/-! A closed literal object, one borrowed method expression and one
dense expected array. Restrict arrow results to single literal atoms. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitBorrowed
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
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpGroupView (checkArray ComparedTo compared)
open StringMatchIterator (ctor)
open RegExpSplitRealm (initial loan)
abbrev lexAll := RegExpArrowScan.lexAll

def atom (s : Text) :=
  simple s || decide (s = [45] ∨ s = [95] ∨ s = [44] ∨ s = [58] ∨ s = [32])

def binding : Reader (String × Text × Bool)
  | .word "var" :: .word n :: .gt :: .lc :: .word "flags" :: .colon :: .text f ::
    .comma :: .word "toString" :: .colon :: .lp :: .rp :: .word "=>" :: .text sep ::
    .rc :: .semi :: ts => do
    guard (safe [] n && atom sep && (f == [] || f == [103]))
    return ((n,sep,f == [103]),ts)
  | _ => none

def call (n : String) : Reader Text
  | .word "assert" :: .dot :: .word "compareArray" :: .lp :: .word "RegExp" ::
    .dot :: .word "prototype" :: .lb :: .word "Symbol" :: .dot :: .word "split" ::
    .rb :: .dot :: .word "call" :: .lp :: .word recv :: .comma :: .text s :: .rp ::
    .comma :: .lb :: ts => do
    guard (recv = n)
    return (s,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((n,sep,g),ts) ← binding (ts.map Lex.Token.kind)
  let (s,ts) ← call n ts
  let (expected,[.rp,.semi]) ← RegExpTextSeparator.Parser.elements 64 ts | none
  return ⟨n,sep,g,s,expected⟩

end JsProof.Test262.RegExpSplitBorrowed
