import FlowSpecs
import Test262Reflexivity

/-! Numeric spelling, binary64 rounding, BigInt precision, property names and class members. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.NumeralTests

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

theorem numeric_half :
    observe "function go(){return 0.5*2===1&&.5===5e-1&&1.e0===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_base :
    observe "function go(){return 0xF_F===255&&0b1010===10&&0o7_7===63}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_more :
    observe "function go(){return 0xF_Fn===255n&&0b1010n===10n&&0o7_7n===63n&&2_000n===2000n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_property :
    observe "function go(){return ({0.1:42})['0.1']===42&&({1e3:24})[1000]===24}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_min :
    observe "function go(){return 5e-324>0&&2e-324===0&&!Object.is(0,-1e-480)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_round :
    observe "function go(){return 9007199254740993===9007199254740992&&9007199254740993n!==9007199254740992n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_huge :
    observe "function go(){return 1e309===1/0&&1e308!==1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_positive :
    observe "function go(){return 1e+2===1_0_0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_unsafe_key :
    observe "function go(){return ({9007199254740993:'a'})['9007199254740992']==='a'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_precise :
    observe "function go(){return 0.100000000000000000000000000000000003===0.1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_legacy :
    observe "function go(){return 00}" =
      .parsedError := by kernel_rfl

theorem numeric_unsafe :
    observe "function go(){return 0x1.2}" =
      .parsedError := by kernel_rfl

theorem numeric_no_trailing :
    observe "function go(){return .4__2}" =
      .parsedError := by kernel_rfl

theorem numeric_round_up :
    observe "function go(){return 9007199254740995===9007199254740996&&0x20_0000_0000_0003===9007199254740996}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_tie_down :
    observe "function go(){return 0x20_0000_0000_0001===9007199254740992&&0o400000000000000001===9007199254740992}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_hex_e :
    observe "function go(){return 0xE+1===15&&0xFe-1===253&&0xE_0n-1n===223n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_extra_zero :
    observe "function go(){return 123000000000000000000000000000000000000000000n!==123n&&100000000000000000000000000000000000000000000===1e44}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_wide_fraction :
    observe "function go(){return .0_1_0e+0_2===1&&10.0_0e-1===1&&1.e2===.1E+3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_subnormal :
    observe "function go(){return 3e-324===5e-324&&1e-324===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_negative :
    observe "function go(){return Object.is(-.0,-0)&&Object.is(-1e-400,-0)&&-1e500===-1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_binary_sum :
    observe "function go(){return .1+.2!==.3&&.1+.2===.30000000000000004}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_big_property :
    observe "function go(){return ({9007199254740993n:'k'})[9007199254740993n]==='k'&&({0xffn:2})['255']===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_property_keys :
    observe "function go(){const a={.5:1,1e-7:2,1e+21:3};return a['0.5']===1&&a['1e-7']===2&&a['1e+21']===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_property_infinite :
    observe "function go(){return ({1e500:2})['Infinity']===2&&({1e-500:7})['0']===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_property_methods :
    observe "function go(){const a={1.5(){return 2},get 0xff(){return 6},1_000n:3};return a[1.5]()+a[255]+a[1e3]===11}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_class_numbers :
    observe "function go(){class A{0x1=1;.5(){return this[1]};static 10n(){return 5}}const a=new A;return a[.5]()+A[10]()===(.1+.5)*10}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_after_dot :
    observe "function go(){return 1..missing===undefined}" =
      .blocked "primitive wrapper" := by kernel_rfl

theorem numeric_after_big :
    observe "function go(){return 0x10n.missing===undefined}" =
      .blocked "primitive wrapper" := by kernel_rfl

theorem numeric_after_power :
    observe "function go(){return 1.e2.missing===undefined}" =
      .blocked "primitive wrapper" := by kernel_rfl

theorem numeric_after_prefix :
    observe "function go(){return 0x1f.missing===undefined}" =
      .blocked "primitive wrapper" := by kernel_rfl

-- Both spellings are legal syntax. A divergent set of permitted
-- roundings or an unsupported exponent gives no token and no theorem
-- about a runtime exception.
theorem divergent_roundings :
    Reader.Numeric.parse (bytes "1.000000000000000111022302462515654042") = none := by kernel_rfl

theorem unsupported_exponent :
    Reader.Numeric.parse (bytes "1e4097") = none := by kernel_rfl

end JsProof.Flow.NumeralTests

#print axioms JsProof.Flow.NumeralTests.divergent_roundings
#print axioms JsProof.Flow.NumeralTests.unsupported_exponent

#print axioms JsProof.Flow.NumeralTests.numeric_half
#print axioms JsProof.Flow.NumeralTests.numeric_base
#print axioms JsProof.Flow.NumeralTests.numeric_more
#print axioms JsProof.Flow.NumeralTests.numeric_property
#print axioms JsProof.Flow.NumeralTests.numeric_min
#print axioms JsProof.Flow.NumeralTests.numeric_round
#print axioms JsProof.Flow.NumeralTests.numeric_huge
#print axioms JsProof.Flow.NumeralTests.numeric_positive
#print axioms JsProof.Flow.NumeralTests.numeric_unsafe_key
#print axioms JsProof.Flow.NumeralTests.numeric_precise
#print axioms JsProof.Flow.NumeralTests.numeric_legacy
#print axioms JsProof.Flow.NumeralTests.numeric_unsafe
#print axioms JsProof.Flow.NumeralTests.numeric_no_trailing
#print axioms JsProof.Flow.NumeralTests.numeric_round_up
#print axioms JsProof.Flow.NumeralTests.numeric_tie_down
#print axioms JsProof.Flow.NumeralTests.numeric_hex_e
#print axioms JsProof.Flow.NumeralTests.numeric_extra_zero
#print axioms JsProof.Flow.NumeralTests.numeric_wide_fraction
#print axioms JsProof.Flow.NumeralTests.numeric_subnormal
#print axioms JsProof.Flow.NumeralTests.numeric_negative
#print axioms JsProof.Flow.NumeralTests.numeric_binary_sum
#print axioms JsProof.Flow.NumeralTests.numeric_big_property
#print axioms JsProof.Flow.NumeralTests.numeric_property_keys
#print axioms JsProof.Flow.NumeralTests.numeric_property_infinite
#print axioms JsProof.Flow.NumeralTests.numeric_property_methods
#print axioms JsProof.Flow.NumeralTests.numeric_class_numbers
#print axioms JsProof.Flow.NumeralTests.numeric_after_dot
#print axioms JsProof.Flow.NumeralTests.numeric_after_big
#print axioms JsProof.Flow.NumeralTests.numeric_after_power
#print axioms JsProof.Flow.NumeralTests.numeric_after_prefix
