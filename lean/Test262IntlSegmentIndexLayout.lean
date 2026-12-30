import Test262PromiseMethodLex

/-!
Lexical inventory shared by the expression reader and executor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentIndex
open Values


def text (s : String) := (bytes s).map Char.toNat

inductive Mode where
  | throws | outside
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Index where
  | symbol | literal (z : Int) | big (z : Int) | bigLength
  | length | nextTenth | integer (z : Int) | string (s : Text)
  | positiveInfinity | negativeInfinity
  | ordinaryString | ordinaryNumber | exotic
  deriving DecidableEq, Repr, Lean.ToExpr

def Mode.name : Mode → String
  | .throws => "index_throws"
  | .outside => "index_to_out_of_bound"

def Mode.source : Mode → List Index
  | .throws => [.symbol,.literal 0,.literal (-1),.literal 1,.big 0,.big 1,.big (-1),.bigLength]
  | .outside => [.length,.nextTenth,.integer (-1),.integer (-2),.string (text "-1"),
    .string (text "-2"),.string (text "-1.1"),.positiveInfinity,.negativeInfinity,
    .string (text "Infinity"),.string (text "-Infinity"),.ordinaryString,.ordinaryNumber,.exotic]
end JsProof.Test262.IntlSegmentIndex
