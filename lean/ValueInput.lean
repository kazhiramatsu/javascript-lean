import ValueLogic

set_option backward.match.sparseCases false

namespace JsProof.Values

-- Literal numbers are decimal integers with an explicit sign so that -0
-- survives the read. String literals store UTF-16 units, not Unicode scalars.
inductive Literal where
  | undef | null | flag (b : Bool) | big (i : Int)
  | number (negative : Bool) (magnitude : Nat)
  | nan | infinity (negative : Bool)
  | text (units : List Nat)
  deriving Repr, Lean.ToExpr

inductive Test where
  | isNull | isUndefined | isNullish
  | isZero | isNegZero | isPosZero | isNaN | isFinite
  deriving Repr, Lean.ToExpr

-- Every nonconstant leaf refers to the single, lexically bound argument.
inductive Atom where
  | input
  | lit (v : Literal)
  | test (t : Test)
  | length (optional : Bool)
  | unit (optional : Bool) (index : Nat)
  | longer (index : Nat)
  deriving Repr, Lean.ToExpr

structure Decl where
  name : String
  offset : Nat
  exported : Bool
  param : String
  body : Tree Atom
  deriving Repr, Lean.ToExpr

end JsProof.Values
