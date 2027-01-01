import FlowSpecs
import Test262Reflexivity

/-! Primitive calls, zero arguments, signed zeros, exact integers and different native errors. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConversionTests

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

theorem empty_casts :
    observe "function go(){return String()===''&&Boolean()===false&&Number()===0&&isNaN()&& !isFinite()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem undef_casts :
    observe "function go(){return String(undefined)==='undefined'&&Number.isNaN(Number(undefined))&& !Number.isNaN(undefined)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bool_casts :
    observe "function go(){return Boolean(-1n)&&Boolean(Symbol.toPrimitive)&&Boolean('0')&& !Boolean(-0)&& !Boolean(0n)&& !Boolean(0/0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_big_to_number :
    observe "function go(){return Number(1n)===1&&Number(9007199254740993n)===9007199254740992&&Number(-9007199254740995n)===-9007199254740996}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_signed_zero :
    observe "function go(){return 1/Number('-0')===-1/0&&String(-0)==='0'&&BigInt(-0)===0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_big_to_text :
    observe "function go(){return String(-300n)==='-300'&&String(false)==='false'&&String(null)==='null'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_symbol_text :
    observe "function go(){return String(Symbol.toPrimitive)==='Symbol(Symbol.toPrimitive)'&&String(Symbol.toStringTag)==='Symbol(Symbol.toStringTag)'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_number_symbol :
    observe "function go(){return Number(Symbol.hasInstance)}" =
      .done (.error .typeError) := by kernel_rfl

theorem big_int_basic :
    observe "function go(){return BigInt(true)===1n&&BigInt(false)===0n&&BigInt(-12)===-12n&&BigInt(57n)===57n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem big_int_strings :
    observe "function go(){return BigInt('  +123  ')===123n&&BigInt('0b101')===5n&&BigInt('0xa')===10n&&BigInt('0o14')===12n&&BigInt('')===0n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem big_int_no_arg :
    observe "function go(){return BigInt()}" =
      .done (.error .typeError) := by kernel_rfl

theorem big_int_null :
    observe "function go(){return BigInt(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem big_int_symbol :
    observe "function go(){return BigInt(Symbol.toStringTag)}" =
      .done (.error .typeError) := by kernel_rfl

theorem big_int_frac :
    observe "function go(){return BigInt(1.5)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem big_int_infinite :
    observe "function go(){return BigInt(-1/0)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem big_int_nan :
    observe "function go(){return BigInt(0/0)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem big_int_syntax :
    observe "function go(){return BigInt('1.5')}" =
      .done (.error .syntaxError) := by kernel_rfl

theorem big_int_bad_sign :
    observe "function go(){return BigInt('-0x2')}" =
      .done (.error .syntaxError) := by kernel_rfl

theorem big_int_syntax_catch :
    observe "function go(){try{BigInt('12n')}catch(e){return e instanceof SyntaxError&&e.name==='SyntaxError'}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_global_nan :
    observe "function go(){return isNaN('foo')&& !isNaN(' ')&&isFinite('0b101')&& !isFinite('Infinity')&&isFinite(null)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_global_nan_big :
    observe "function go(){return isNaN(0n)}" =
      .done (.error .typeError) := by kernel_rfl

theorem cast_global_finite_symbol :
    observe "function go(){return isFinite(Symbol.toPrimitive)}" =
      .done (.error .typeError) := by kernel_rfl

theorem cast_noncoercive :
    observe "function go(){return !Number.isInteger(true)&& !Number.isFinite('0')&& !Number.isNaN('abc')&& !Number.isSafeInteger(1n)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_number_test :
    observe "function go(){return Number.isNaN(0/0)&& !Number.isFinite(1/0)&&Number.isFinite(-0)&& !Number.isInteger(1.5)&&Number.isInteger(-0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_magnitude :
    observe "function go(){return Number.isSafeInteger(-9007199254740991)&& !Number.isSafeInteger(9007199254740992)&&Number.isInteger(9007199254740992)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_static_noarg :
    observe "function go(){return !Number.isInteger()&& !Number.isFinite()&& !Number.isNaN()&& !Number.isSafeInteger()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_method_bracket :
    observe "function go(){return Number['isInteger'](3)&&Number['isFinite'](2)}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ConversionTests

#print axioms JsProof.Flow.ConversionTests.empty_casts
#print axioms JsProof.Flow.ConversionTests.undef_casts
#print axioms JsProof.Flow.ConversionTests.bool_casts
#print axioms JsProof.Flow.ConversionTests.cast_big_to_number
#print axioms JsProof.Flow.ConversionTests.cast_signed_zero
#print axioms JsProof.Flow.ConversionTests.cast_big_to_text
#print axioms JsProof.Flow.ConversionTests.cast_symbol_text
#print axioms JsProof.Flow.ConversionTests.cast_number_symbol
#print axioms JsProof.Flow.ConversionTests.big_int_basic
#print axioms JsProof.Flow.ConversionTests.big_int_strings
#print axioms JsProof.Flow.ConversionTests.big_int_no_arg
#print axioms JsProof.Flow.ConversionTests.big_int_null
#print axioms JsProof.Flow.ConversionTests.big_int_symbol
#print axioms JsProof.Flow.ConversionTests.big_int_frac
#print axioms JsProof.Flow.ConversionTests.big_int_infinite
#print axioms JsProof.Flow.ConversionTests.big_int_nan
#print axioms JsProof.Flow.ConversionTests.big_int_syntax
#print axioms JsProof.Flow.ConversionTests.big_int_bad_sign
#print axioms JsProof.Flow.ConversionTests.big_int_syntax_catch
#print axioms JsProof.Flow.ConversionTests.cast_global_nan
#print axioms JsProof.Flow.ConversionTests.cast_global_nan_big
#print axioms JsProof.Flow.ConversionTests.cast_global_finite_symbol
#print axioms JsProof.Flow.ConversionTests.cast_noncoercive
#print axioms JsProof.Flow.ConversionTests.cast_number_test
#print axioms JsProof.Flow.ConversionTests.cast_magnitude
#print axioms JsProof.Flow.ConversionTests.cast_static_noarg
#print axioms JsProof.Flow.ConversionTests.cast_method_bracket
