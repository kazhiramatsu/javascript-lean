import Test262Arguments

/-! Non-simple formals require an unmapped arguments object even
when the Script itself is sloppy. A directive in the function also
selects an unmapped object, independently of the caller's mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.UnmappedScripts
open DescriptorScripts

inductive Last where
  | fallback (initial : Scalar) (supplied : Option Scalar)
  | rest (values : List Scalar)
  | pattern (items : List (Option Scalar))
  deriving Lean.ToExpr, Repr

structure Call where
  out : String
  first : String
  second : String
  head : Scalar
  tail : Last
  code : List Statement
  expected : Scalar
  deriving Lean.ToExpr, Repr

inductive Program where
  | nonSimple (p : Call)
  | directive (p : ArgumentScripts.Program)
  | deletion (expected : Bool)
  deriving Lean.ToExpr, Repr

-- The output variable is a fresh outer binding. No declaration,
-- assignment to the arguments binding, or call into arbitrary code
-- can replace it. Only its scalar value escapes the activation.
def permitted (p : Call) : Statement → Bool
  | .assign x (.name y) =>
    x == p.out && (y == p.first || y == p.second)
  | .assign x (.scalar _) => x == p.first || x == p.second
  | .act (.write (.name "arguments") (.scalar _) (.scalar _)) => true
  | .act (.delete (.name "arguments") (.scalar _)) => true
  | .same _ x y => ArgumentScripts.simple [p.first,p.second] x &&
      ArgumentScripts.simple [p.first,p.second] y
  | _ => false

def exportValue (out : String) : Statement → Bool
  | .assign name _ => name == out
  | _ => false

def Call.admissible (p : Call) : Bool :=
  p.code.all (permitted p) && p.code.any (exportValue p.out)

def Call.frame (p : Call) : ArgumentScripts.Program := ⟨[p.first,p.second],[],p.code⟩

end JsProof.Test262.UnmappedScripts
