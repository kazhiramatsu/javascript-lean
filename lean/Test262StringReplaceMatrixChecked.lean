import Test262StringReplaceMatrixAction

/-! The matrix and all stand-alone assertions must succeed. A caller
cannot substitute a different intrinsic table or drop a rejected row. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

structure Plan where
  actions : List Action
  matrix : LiteralMatrix.Program
  deriving Repr, Lean.ToExpr

def Plan.check (p : Plan) := p.actions.all Action.check && p.matrix.valid

structure Completed (p : Plan) : Prop where
  entry : method ∈ JsProof.Test262.Properties.standard "String"
  selected : read 0 request.property (.object 1)
  numeric : ∀ n v, LiteralProtocol.one n = some v → NumberText.render n = some v
  actions : ∀ a ∈ p.actions, a.TrueInRealm
  matrix : LiteralMatrix.Satisfied p.matrix
  dispatch : LiteralProtocol.Coverage p.matrix

theorem completed {p : Plan} (yes : p.check = true) : Completed p := by
  obtain ⟨all,ok⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨definition,found,fun _ _ v => numeric_coercion v,
    fun _ h => true_in_realm (LiteralMatrix.accepted all h),
    LiteralMatrix.satisfied ok,LiteralProtocol.coverage ok⟩

end JsProof.Test262.StringReplaceMatrix
