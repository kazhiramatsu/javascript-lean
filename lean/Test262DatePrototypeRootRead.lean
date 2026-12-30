import Test262DatePrototypeRootRealm
import Test262StringLiteralScan

/-! The right hand references of both comparisons are read from the
source. No user-supplied methods, globals or mutations are allowed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePrototypeRoot
open Objects
open DatePeerCopy (ctor original descriptor fn)
open GeneratorMeta (key V)

abbrev lexAll := StringLiteralScan.lexAll
abbrev Tokens := List Lex.Kind

structure Program where
  test : Bool
  expected : V
  deriving Lean.ToExpr

def flag : String → Option Bool
  | "false" => some false
  | "true" => some true
  | _ => none

def reference : Tokens → Option V
  | [.word "Object",.dot,.word "prototype",.rp,.semi] => some (.object 3)
  | [.word "Date",.dot,.word "prototype",.rp,.semi] => some (.object 1)
  | [.word "null",.rp,.semi] => some (.primitive .null)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "Date" :: .dot :: .word "prototype" :: .word "instanceof" ::
      .word "Date" :: .comma :: .word answer :: .rp :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word "Date" :: .dot :: .word "prototype" :: .dot :: .word "__proto__" ::
      .comma :: xs := ts.map Lex.Token.kind | none
  return ⟨← flag answer,← reference xs⟩

end JsProof.Test262.DatePrototypeRoot
