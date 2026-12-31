import Test262FunctionLiteralClosureAccess
import Test262CompoundNumbers

/-! Read the captured z separately in each closure. Unary minus is applied at the parsed location, including the final negation outside the right-hand call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)

abbrev multiply := JsProof.Test262.Compound.ArithmeticNumber.product

def signed (minus : Bool) (x : Number) := if minus then x.negate else x

structure Invocation where
  minusZ : Bool
  n : Nat
  minusX : Bool
  minusY : Bool
  left : Nat
  right : Nat
  opposite : Bool
  deriving Lean.ToExpr

def Invocation.z (p : Invocation) := signed p.minusZ (.ofNat p.n)
def Invocation.actual (p : Invocation) := Number.ofNat p.left
def Invocation.expected (p : Invocation) := Number.ofNat p.right
def Invocation.state (p : Invocation) := prepared p.z p.minusX p.minusY

def runCalls (p : Invocation) : Option Bool := do
  let a ← multiply (signed p.minusX p.actual) p.z
  let b ← multiply (signed p.minusY p.expected) p.z
  return (signed p.opposite b).sameValue a

def Called (strict : Bool) (h : Store) (m : Member) (c z v : Number) :=
  Receiver strict h m c ∧ HasZ strict m c z ∧
  multiply (signed m.negate c) z = some v

end JsProof.Test262.FunctionLiteralClosure
