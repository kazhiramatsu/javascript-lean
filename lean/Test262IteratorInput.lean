import Test262IteratorSource
import Test262StringRegExpScan

/-! Only operand positions allow the slash token. A computed symbol
key cannot be substituted by a printed string or a different symbol. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorObjects.Parser
open TypedArrayBrands (Reader Tokens)

def source : Reader Source
  | .text s :: .lb :: .word "Symbol" :: .dot :: .word "iterator" ::
      .rb :: .lp :: .rp :: xs => some (.string s,xs)
  | .word "new" :: .word "String" :: .lp :: .rp :: .lb :: .word "Symbol" ::
      .dot :: .word "iterator" :: .rb :: .lp :: .rp :: xs => some (.boxed,xs)
  | .word "/./" :: .lb :: .word "Symbol" :: .dot :: .word "matchAll" ::
      .rb :: .lp :: .text s :: .rp :: xs => some (.regexp s,xs)
  | _ => none

def parent : Reader (String × Source)
  | .word "var" :: .word name :: .gt :: .word "Object" :: .dot ::
      .word "getPrototypeOf" :: .lp :: xs => do
    guard (Realm.scriptIdentifier name)
    let (x,.rp :: .semi :: tail) ← source xs | none
    return ((name,x),tail)
  | _ => none

end JsProof.Test262.IteratorObjects.Parser
