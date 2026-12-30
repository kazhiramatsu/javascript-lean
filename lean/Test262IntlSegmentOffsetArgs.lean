import Test262IntlDateFractionSyntax

/-!
Literal expression inventory shared by parsing and evaluation. No intrinsic-level runtime imports are required here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values


private def ascii (s : String) := (bytes s).map Char.toNat
inductive Arg where
  | integer (n : Nat)
  | negativeZero
  | nan
  | literal (negative : Bool) (lexeme : String)
  | boolean (b : Bool)
  | string (s : Text)
  | null | missing
  | stringer | numberer | custom
  deriving Repr,Lean.ToExpr

def samples : Bool → List Arg
  | true => [.integer 1,.literal false "1.49",.literal false "14.9E-1",.literal false "14.9e-1",
    .string (ascii "1.49"),.string (ascii "14.9E-1"),.string (ascii "14.9e-1"),.boolean true,
    .stringer,.numberer,.custom]
  | false => [.integer 0,.negativeZero,.nan,.literal false "0.49",.literal true "0.49",
    .null,.missing,.boolean false,.string [0xd800,0xdc00],.string [0xd800],.string [0xdc00],
    .string [97],.string [103],.string [0xdd]] ++
    ["0","+0","-0","0.49","+0.49","-0.49","4.9e-1","-4.9e-1","4.9E-1","-4.9E-1"].map
      (fun s => .string (ascii s)) ++ [.stringer,.numberer,.custom]
end JsProof.Test262.IntlSegmentOffset
