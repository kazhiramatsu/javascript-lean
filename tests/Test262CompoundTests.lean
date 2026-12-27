import Test262Compound
import Test262Reflexivity

/-!
Small kernel controls for ordering, result identity, strict equality,
SameValue, negative zero, NaN, indivisible operators and shadowing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Compound.run
#print axioms JsProof.Objects.Compound.calculate
#print axioms JsProof.Objects.Compound.chain_iff
#print axioms JsProof.Objects.Compound.store_iff
#print axioms JsProof.Objects.Compound.update_iff
#print axioms JsProof.Objects.Compound.proceed_iff
#print axioms JsProof.Objects.Compound.run_iff
#print axioms JsProof.Objects.Compound.Executes.unique
#print axioms JsProof.Objects.Compound.short_circuit
#print axioms JsProof.Objects.Compound.no_rhs_after_throw
#print axioms JsProof.Objects.Compound.abrupt_rhs
#print axioms JsProof.Objects.Compound.binary_success
#print axioms JsProof.Objects.Compound.short_circuit_exact
#print axioms JsProof.Objects.Compound.lhs_failed
#print axioms JsProof.Objects.Compound.read_failed
#print axioms JsProof.Objects.Compound.conversion_failed
#print axioms JsProof.Objects.Compound.write_failed
#print axioms JsProof.Objects.Compound.binary_iff
#print axioms JsProof.Objects.Compound.logical_iff
#print axioms JsProof.Objects.Compound.failed_set_strict
#print axioms JsProof.Objects.Compound.failed_set_sloppy
#print axioms JsProof.Objects.Compound.convert_iff
#print axioms JsProof.Objects.Compound.calculate_iff
#print axioms JsProof.Objects.Compound.successful_calculation
#print axioms JsProof.Test262.Compound.lexAll
#print axioms JsProof.Test262.Compound.parse
#print axioms JsProof.Test262.Compound.Program.check
#print axioms JsProof.Test262.Compound.ArithmeticNumber.division_rounded
#print axioms JsProof.Test262.Compound.ArithmeticNumber.remainder_rounded
#print axioms JsProof.Test262.Compound.ArithmeticNumber.bitwise_bits
#print axioms JsProof.Test262.Compound.ArithmeticNumber.shift_bound
#print axioms JsProof.Test262.NumberExponent.odd_iff
#print axioms JsProof.Test262.NumberExponent.zero_exponent
#print axioms JsProof.Test262.NumberExponent.at_infinity
#print axioms JsProof.Test262.NumberExponent.unsupported
#print axioms JsProof.Test262.Compound.ArithmeticNumber.no_approximation
#print axioms JsProof.Test262.Compound.checked_receiver
#print axioms JsProof.Test262.Compound.add_text
#print axioms JsProof.Test262.Compound.left_to_right
#print axioms JsProof.Test262.Compound.Read.binding_local
#print axioms JsProof.Test262.Compound.evaluate_iff
#print axioms JsProof.Test262.Compound.step_iff
#print axioms JsProof.Test262.Compound.process_iff
#print axioms JsProof.Test262.Compound.prepare_iff
#print axioms JsProof.Test262.Compound.execute_iff
#print axioms JsProof.Test262.Compound.run_iff
#print axioms JsProof.Test262.Compound.Ran.unique
#print axioms JsProof.Test262.Compound.Ran.focus
#print axioms JsProof.Test262.Compound.check_iff
#print axioms JsProof.Test262.Compound.pass
#print axioms JsProof.Test262.Compound.Pass.calls
#print axioms JsProof.Test262.Compound.Evaluates.binary

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

theorem wrapper_sum :
    accepted "var n = new Number(2); var t = (n += new String('1')); assert.sameValue(t, '21'); assert.sameValue(n, '21');" = true := by kernel_rfl

theorem negative_zero :
    accepted "var n = -4; assert.sameValue(n %= 2,-0); if (n !== 0) {throw new Test262Error('zero' + (n));}" = true := by kernel_rfl

theorem not_same :
    accepted "var n = -4; n %= 2; assert.sameValue(n,0);" = false := by kernel_rfl

theorem nan_conversion :
    accepted "var n = null; n /= null; if (isNaN(n) !== true) {throw new Test262Error('NaN');} assert.sameValue(n,NaN);" = true := by kernel_rfl

theorem shifts :
    accepted "var n = -2; assert.sameValue(n >>>= 33,2147483647); n <<= 1; assert.sameValue(n,-2);" = true := by kernel_rfl

theorem bitwise :
    accepted "var n = -4; n ^= 1; assert.sameValue(n,-3);" = true := by kernel_rfl

theorem short :
    accepted "var n = false; assert.sameValue(n\u00a0??=\nnew String('absent'),false); assert.sameValue(n,false);" = true := by kernel_rfl

theorem reject_split :
    accepted "var n = 4; n +/**/= 2; assert.sameValue(n,6);" = false := by kernel_rfl

theorem reject_newline :
    accepted "var n = 4; n -= 2; if (n !== 2) {throw/*\n*/new Test262Error('unused');}" = false := by kernel_rfl

theorem constant_sum :
    accepted "var n=5; n+=3; if ('q'+4 !== 'q4') {throw new Test262Error('unused');}" = true := by kernel_rfl

theorem wrong_sum :
    accepted "var n=5; n+=3; if ('q'+4 !== 'q5') {throw new Test262Error('wrong');}" = false := by kernel_rfl

theorem dynamic_sum :
    accepted "var n=5; n+=3; if ('q'+n !== 'q8') {throw new Test262Error('unused');}" = false := by kernel_rfl

theorem reject_shadow :
    accepted "var Number = 4; Number -= 2; assert.sameValue(Number,2);" = false := by kernel_rfl

#print axioms JsProof.Test262.Compound.duplicate_var

theorem retain_var :
    accepted "var _n=7;var _n;_n^=2;assert.sameValue(_n,5);" = true := by kernel_rfl

theorem newline_before_name :
    accepted "var _x=2/*\n*/_x*=5;assert.sameValue(_x,10);" = true := by kernel_rfl

theorem same_line :
    accepted "var _x=2 _x*=5;assert.sameValue(_x,10);" = false := by kernel_rfl

theorem retained_symbols :
    accepted "var sym=Symbol('');var value=sym;assert.sameValue(value ||= 5,sym);var obj={};value=obj;assert.sameValue(value ??= 1,obj);" = true := by kernel_rfl

theorem fresh_symbols :
    accepted "var sym=Symbol('a');var value=Symbol('a');assert.sameValue(value ||= 0,sym);" = false := by kernel_rfl

theorem lazy_bigint :
    accepted "var value=0n;assert.sameValue(value &&= absent,0n);assert.sameValue(value ||= 3n,3n);" = true := by kernel_rfl
end JsProof.Test262.Compound
