import JFlowArithmetic

/-!
Exponentiation after effectful operand evaluation. A successful operand
must be a Number or BigInt. Its expression may still have visible effects
or throw. Both interpreters use the same budget and Number boundary.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Exponent
open JsProof.Flow JsProof.Test262 Comma
variable {sys : Machine} {m : Module} {view : View} {x y : Val}

theorem arithmetic (h : BinaryScript.World) (a : Scalar x) (b : Scalar y) :
    (BinaryScript.calculate .exp h x y).map observe =
      (primitiveBinary .exp x y).map (fun out => (out,h)) :=
  Arithmetic.calculation .exp h a b

theorem operand (a : Scalar x) : SourceConversion.operands m .exp x = Act.pure x :=
  Arithmetic.operand .exp a

theorem source {s t : World} {r : Reply} (a : Scalar x) (b : Scalar y) :
    Runs sys (SourceConversion.binaryOp m .exp x y) s r t ↔
      primitiveBinary .exp x y = some r ∧ s = t :=
  Arithmetic.source .exp a b

theorem same (a : Scalar x) (b : Scalar y) :
    Same sys view (SourceConversion.binaryOp m .exp x y) (fun h =>
      BinaryScript.calculate .exp h x y) :=
  Arithmetic.same .exp a b

variable {a b : Flow.Expr} {p q : BinaryScript.Expr}

/-- Expressions may throw or perform arbitrary matching effects.
Only their successful returns enter the numeric rule. -/
theorem power (left : Matches sys view m a p) (right : Matches sys view m b q)
    (base : Numeric p) (exponent : Numeric q) :
    Matches sys view m (.binary .exp a b) (.binary (.numeric .exp) p q) :=
  Arithmetic.expression .exp left right base exponent

theorem result_scalar {v : Val} (a : Scalar x) (b : Scalar y)
    (ok : primitiveBinary .exp x y = some (.ok v)) : Scalar v :=
  Arithmetic.result_scalar .exp a b ok

theorem Numeric.power (base : Numeric p) (exponent : Numeric q) :
    Numeric (.binary (.numeric .exp) p q) :=
  Arithmetic.numeric .exp base exponent

/-- The compound result can be used directly as either operand of
another power, retaining both the state correspondence and the sort. -/
theorem compose (left : Matches sys view m a p ∧ Numeric p)
    (right : Matches sys view m b q ∧ Numeric q) :
    Matches sys view m (.binary .exp a b) (.binary (.numeric .exp) p q) ∧
      Numeric (.binary (.numeric .exp) p q) :=
  ⟨power left.1 right.1 left.2 right.2,left.2.power right.2⟩


end JsProof.JSCert.FlowBridge.Exponent
