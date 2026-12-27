import Test262TypedArrayBrand
import Test262BuiltinProbe

/-! Pure binding and observation prefixes, ending with the complete
three-argument descriptor helper or the paired accessor checks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayProperties
open TypedArrayBrands

abbrev lexAll := AccessorScan.lexAll

inductive Operand where
  | literal (constant : SearchScripts.Scalar)
  | read (target : Ref)
  | metadata (target : Ref) (name : String)
  | typeOf (target : Ref)
  | arrayToString
  deriving Repr, Lean.ToExpr

inductive Setup where
  | bind (name : String) (initial : Atom)
  | same (actual expected : Operand)
  deriving Repr, Lean.ToExpr

structure Address where
  target : Ref
  key : Member
  deriving Repr, Lean.ToExpr

structure Claims where
  value : Option Operand
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

inductive Request where
  | data (atSite : Address) (claims : Claims)
  | accessors (nonEnumerable configurable : Address)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : List Setup
  final : Request
  deriving Repr, Lean.ToExpr

end JsProof.Test262.TypedArrayProperties
