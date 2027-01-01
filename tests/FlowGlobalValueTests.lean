import FlowSpecs
import Test262Reflexivity

/-! Exact numeric constants, immutable global values and strict assignment failures. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.GlobalValueTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem globals_absent :
    observe "function go(){return undefined===void 0&&NaN!==NaN&&Infinity===1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem globals_signed :
    observe "function go(){return 1/Infinity===0&&1/(-Infinity)===0&&Object.is(1/(-Infinity),-0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem globals_types :
    observe "function go(){return typeof undefined==='undefined'&&typeof NaN==='number'&&typeof Infinity==='number'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem globals_record :
    observe "function go(){const a={NaN,Infinity,undefined};return Number.isNaN(a.NaN)&&a.Infinity===Infinity&&a.undefined===void 0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_fixed :
    observe "function go(){return Number.POSITIVE_INFINITY===Infinity&&Number.NEGATIVE_INFINITY===-Infinity&&Number.isNaN(Number.NaN)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_extrema :
    observe "function go(){return Number.MAX_VALUE===1.7976931348623157e308&&Number.MIN_VALUE===5e-324}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_underflow :
    observe "function go(){return Number.MIN_VALUE>0&&Number.MIN_VALUE/2===0&&1/Number.MIN_VALUE===Infinity}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_overflow :
    observe "function go(){return Number.isFinite(Number.MAX_VALUE)&&Number.MAX_VALUE*2===Infinity}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_epsilon :
    observe "function go(){return Number.EPSILON===2.220446049250313e-16&&1+Number.EPSILON>1&&1+Number.EPSILON/2===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_safe_bounds :
    observe "function go(){return Number.MIN_SAFE_INTEGER===-9007199254740991&&Number.MAX_SAFE_INTEGER===9007199254740991}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_big_exact :
    observe "function go(){return BigInt(Number.MAX_SAFE_INTEGER)===9007199254740991n&&BigInt(Number.MIN_SAFE_INTEGER)===-9007199254740991n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_syntax :
    observe "function go(){return Number['MAX_SAFE_INTEGER']===Number.MAX_SAFE_INTEGER&&Math['PI']===Math.PI}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem math_e_pi :
    observe "function go(){return Math.E===2.718281828459045&&Math.PI===3.141592653589793}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem math_logs :
    observe "function go(){return Math.LOG2E===1.4426950408889634&&Math.LOG10E===0.4342944819032518}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem math_natural :
    observe "function go(){return Math.LN2===0.6931471805599453&&Math.LN10===2.302585092994046}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem math_roots :
    observe "function go(){return Math.SQRT1_2===0.7071067811865476&&Math.SQRT2===1.4142135623730951}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem number_strict :
    observe "function go(){Number.EPSILON=0}" =
      .done (.error .typeError) := by kernel_rfl

theorem number_update :
    observe "function go(){return Number.NaN++}" =
      .done (.error .typeError) := by kernel_rfl

theorem math_delete :
    observe "function go(){return delete Math.PI}" =
      .done (.error .typeError) := by kernel_rfl

theorem math_update :
    observe "function go(){return ++Math.LOG10E}" =
      .done (.error .typeError) := by kernel_rfl

theorem global_readonly :
    observe "function go(){Infinity=-1}" =
      .done (.error .typeError) := by kernel_rfl

theorem global_nanset :
    observe "function go(){NaN+=5}" =
      .done (.error .typeError) := by kernel_rfl

theorem global_undefset :
    observe "function go(){undefined=undefined}" =
      .done (.error .typeError) := by kernel_rfl

theorem global_bad_delete :
    observe "function go(){return delete undefined}" =
      .parsedError := by kernel_rfl

theorem math_skip :
    observe "function go(){return (Math.PI||=42)===Math.PI&&Number.isNaN(Number.NaN??=1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem global_skip :
    observe "function go(){return (Infinity??=0)===Infinity&&Number.isNaN(NaN&&=7)}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.GlobalValueTests

#print axioms JsProof.Flow.GlobalValueTests.globals_absent
#print axioms JsProof.Flow.GlobalValueTests.globals_signed
#print axioms JsProof.Flow.GlobalValueTests.globals_types
#print axioms JsProof.Flow.GlobalValueTests.globals_record
#print axioms JsProof.Flow.GlobalValueTests.number_fixed
#print axioms JsProof.Flow.GlobalValueTests.number_extrema
#print axioms JsProof.Flow.GlobalValueTests.number_underflow
#print axioms JsProof.Flow.GlobalValueTests.number_overflow
#print axioms JsProof.Flow.GlobalValueTests.number_epsilon
#print axioms JsProof.Flow.GlobalValueTests.number_safe_bounds
#print axioms JsProof.Flow.GlobalValueTests.number_big_exact
#print axioms JsProof.Flow.GlobalValueTests.number_syntax
#print axioms JsProof.Flow.GlobalValueTests.math_e_pi
#print axioms JsProof.Flow.GlobalValueTests.math_logs
#print axioms JsProof.Flow.GlobalValueTests.math_natural
#print axioms JsProof.Flow.GlobalValueTests.math_roots
#print axioms JsProof.Flow.GlobalValueTests.number_strict
#print axioms JsProof.Flow.GlobalValueTests.number_update
#print axioms JsProof.Flow.GlobalValueTests.math_delete
#print axioms JsProof.Flow.GlobalValueTests.math_update
#print axioms JsProof.Flow.GlobalValueTests.global_readonly
#print axioms JsProof.Flow.GlobalValueTests.global_nanset
#print axioms JsProof.Flow.GlobalValueTests.global_undefset
#print axioms JsProof.Flow.GlobalValueTests.global_bad_delete
#print axioms JsProof.Flow.GlobalValueTests.math_skip
#print axioms JsProof.Flow.GlobalValueTests.global_skip
