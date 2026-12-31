import Test262FunctionMembershipProxy

/-! All admitted array elements are primitives. On the left they follow the ordinary constructor's inherited method. As the explicit receiver of the same method, they are non-callable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembership
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)

inductive Atom where
  | number (n : Nat) | either (b : Bool) | string (s : Text) | null | missing
  deriving Lean.ToExpr

def Atom.value : Atom → V
  | .number n => num n
  | .either b => flag b
  | .string s => .primitive (.text s)
  | .null => .primitive .null
  | .missing => .undef

theorem primitive (a : Atom) (f : ObjectId) (yes : callable f = true)
    (inherited : Picked initial f tag method) :
    instanceOps.Applied initial a.value (.object f) (.normal false,initial) := by
  apply RelationOrder.InstanceOps.run_iff.mp
  rw [FunctionHeritage.inherited inherited (by rfl)]
  exact HasInstance.primitive yes rfl (by intro i; cases a <;> intro bad <;> cases bad)

theorem nonobject (a : Atom) :
    HasInstance.ResultOf base initial a.value (.object objCtor) (.normal false,initial) := by
  apply HasInstance.run_iff.mp
  cases a <;> rfl

end JsProof.Test262.FunctionMembership
