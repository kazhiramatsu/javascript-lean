import Test262FunctionBodyConversionObject

/-! Both the heap conversion and the shared dynamic-function relation project the same thrown value and the same single callback trace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBodyConversion
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

structure Program where
  form : Form
  params : List Text
  thrown : Datum
  expected : Datum
  deriving Lean.ToExpr

def check (p : Program) := Harness.same p.thrown p.expected

def Verified (p : Program) :=
  let v := Scalar.literal p.thrown
  p.thrown = p.expected ∧
    ∀ t, Aborted t v ∧
      Created t (builder p.form p.params v) (.thrown v) (after t v) ∧
      ∀ host, construct host t (builder p.form p.params v) = some (.thrown v,after t v)

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨(Harness.same_iff _ _).mp ok,
    fun t => ⟨aborted t _,ordered t _ _ _,fun host => host_independent host t _ _ _⟩⟩

theorem exact {p} : check p = true ↔ Verified p :=
  ⟨verified,fun ok => (Harness.same_iff _ _).mpr ok.1⟩

end JsProof.Test262.FunctionBodyConversion
