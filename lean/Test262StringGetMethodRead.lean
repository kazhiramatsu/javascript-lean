import Test262StringGetMethodParser

/-! Consume both complete loops. Bind the helper to the script shape.
A replacement value appears only in the fallback assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.StringGetMethod
open Objects
open Objects.Iteration
open Objects.RegExpReceiver (Method)
open SpeciesMeta (Family World root base fnProto symbol sees seen)
open PrimitiveHome (key)
open Symbols (Constant)
open Values (Text Datum Number)
open Objects.Strings
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := RegExpArrowScan.lexAll

namespace Parser

def expected (m : Method) (d : Option (String × Deep)) (assertion : String) : Reader Expected :=
  fun ts => do
    match m,assertion,ts with
    | .matching,"deepEqual",.rp :: .comma :: .word ref :: ts =>
      let some (name,e) := d | none
      guard (name == ref)
      return (.deep e,ts)
    | .replace,"sameValue",.comma :: .text r :: .rp :: .comma :: .text z :: ts =>
      return (.replaced r z,ts)
    | .search,"sameValue",.rp :: .comma :: .decimal n :: ts =>
      guard (decide (n ≤ 2^53))
      return (.position (.ofNat n),ts)
    | .search,"sameValue",.rp :: .comma :: .sign true :: .decimal n :: ts =>
      guard (decide (n ≤ 2^53))
      return (.position (Number.ofNat n).negate,ts)
    | .split,"compareArray",.rp :: .comma :: .lb :: ts =>
      let (vs,u) ← texts 16 [] ts
      return (.parts vs,u)
    | _,_,_ => none

def whole (ts : Tokens) : Option Program := do
  let (f,ts) ← factory ts
  let (ref,ts) ← deep f ts
  let ((v,vs),.word assertion :: .lp :: ts) ← loop f ref ts | none
  let (s,ts) ← invocation f v ts
  let (x,.rp :: .semi :: .rc :: ts) ← expected f.method ref assertion ts | none
  let ((w,ws),.word "throws" :: .lp :: .word name :: .comma :: .lp :: .rp ::
    .word "=>" :: ts) ← loop f ref ts | none
  let (probe,[.rp,.rp,.semi,.rc]) ← invocation f w ts | none
  return ⟨f.query,vs,s,x,ws,probe,← RegExpReceiver.target name⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  Parser.whole (ts.map Lex.Token.kind)

end JsProof.Test262.StringGetMethod
