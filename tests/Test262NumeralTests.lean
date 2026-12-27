import Test262NumeralEval
import Test262Reflexivity

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Numeral.Tests

private def observes (strict : Bool) (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  return check strict p

private def checked := observes true

theorem signed_zero : checked r#"if (-0 !== +0) { throw new Test262Error("zeros"); }"# = some true := by kernel_rfl
theorem signed_zero_same : checked r#"assert.sameValue(-0,0);"# = some false := by kernel_rfl
theorem small_negative : checked r#"assert.sameValue(-1e-400,-0);"# = some true := by kernel_rfl
theorem nearest_even : checked r#"assert.sameValue(9_007_199_254_740_993,0x20000000000000);"# = some true := by kernel_rfl
theorem nearest_up : checked r#"assert.sameValue(9007199254740995,9007199254740996);"# = some true := by kernel_rfl
theorem different_integer : checked r#"assert.sameValue(0x20000000000002,0x20000000000003);"# = some false := by kernel_rfl
theorem fraction : checked r#"assert.sameValue(+.0_012E+0_3,1.2);"# = some true := by kernel_rfl
theorem different_exponent : checked r#"assert.sameValue(0.03e-01,0.03);"# = some false := by kernel_rfl
theorem radices : checked r#"assert.sameValue(0xF_e,0b11_111_110);assert.sameValue(0o37_6,254);"# = some true := by kernel_rfl
theorem reference : checked r#"assert.throws(ReferenceError,function () { E22-0x9 });"# = some true := by kernel_rfl
theorem legacy_name : checked r#"assert.throws(ReferenceError,function () { e_2 });"# = none := by kernel_rfl
theorem missing_last : checked r#"assert.sameValue(1,1);assert.sameValue(7,8);"# = some false := by kernel_rfl
theorem compact_power : checked r#"assert.sameValue(1_000.0_1e-2,10.0001);"# = some true := by kernel_rfl
theorem changed_key : checked r#"if (1.2e+3 !== 12) { throw new Test262Error("exponent"); }"# = some false := by kernel_rfl
theorem negative_hex : checked r#"assert.sameValue(-0x0,-0);"# = some true := by kernel_rfl
theorem round_zero : checked r#"assert.sameValue(1e-400,-0);"# = some false := by kernel_rfl
theorem increment : checked r#"assert.sameValue(1,++1);"# = none := by kernel_rfl
theorem split_exponent : checked r#"assert.sameValue(123e/**/2,12300);"# = none := by kernel_rfl
theorem split_sign : checked r#"assert.sameValue(123e+ 2,12300);"# = none := by kernel_rfl
theorem throw_line : checked r#"if (10 !== 10) { throw /*
*/ new Test262Error("zero"); }"# = none := by kernel_rfl
theorem extra_effect : checked r#"assert.sameValue(1,1); hit();"# = none := by kernel_rfl

theorem legacy_ok : observes false "assert.sameValue(012,10);assert.sameValue(009.9,9.9);" = some true := by kernel_rfl
theorem legacy_strict : observes true "assert.sameValue(012,10);" = some false := by kernel_rfl
theorem unreachable_legacy : observes true "assert.throws(ReferenceError,function(){ E+07 });" = some false := by kernel_rfl
theorem legacy_decimal_exponent : observes false "assert.sameValue(08.0e0_2,800);" = some true := by kernel_rfl

private def unknown (s : String) := (value false (s.toList.map Char.toNat)).isNone

theorem malformed_or_outside_budget :
    ["0x_1","0b","0b1102","0o89","0xFF_","0_.0","0_0","_.4","1__2","1.e+","0.1_e3","1.0e_2","3e+_2","01.1","077e3","08_9","08.3_e0","999999999999999999999","1e-4097","0x1p2","0o7n","0xF__F"].all unknown = true := by kernel_rfl

private def direct (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let p ← Direct.parse ts
  return Direct.check p

theorem rejected_before_write : direct r#"var y;assert.throws(SyntaxError,function(){eval("y=0b1;y=0123;");});"# = some true := by kernel_rfl
theorem legal_eval : direct r#"var y;assert.throws(SyntaxError,function(){eval("y=0b1;y=0o123;");});"# = some false := by kernel_rfl
theorem unknown_eval : direct r#"var y;assert.throws(SyntaxError,function(){eval("y=7; z=0123;");});"# = none := by kernel_rfl
theorem bad_radix : direct r#"var y;assert.throws(SyntaxError,function(){eval("y=7;y=0xH;");});"# = some false := by kernel_rfl
theorem unsupported_call : direct r#"var y;assert.throws(SyntaxError,function(){eval("y=f();y=012;");});"# = none := by kernel_rfl

end JsProof.Test262.Numeral.Tests

#print axioms JsProof.Test262.Numeral.strip_iff
#print axioms JsProof.Test262.Numeral.Spelling.erases
#print axioms JsProof.Test262.Numeral.Spelling.unique
#print axioms JsProof.Test262.Numeral.leading
#print axioms JsProof.Test262.Numeral.trailing
#print axioms JsProof.Test262.Numeral.adjacent
#print axioms JsProof.Test262.Numeral.value_iff
#print axioms JsProof.Test262.Numeral.Denotes.unique
#print axioms JsProof.Test262.Numeral.Denotes.not_nan
#print axioms JsProof.Test262.Numeral.strict_implies_sloppy
#print axioms JsProof.Test262.Numeral.strict_legacy
#print axioms JsProof.Test262.Numeral.Scanner.complete
#print axioms JsProof.Test262.Numeral.Scanner.sound
#print axioms JsProof.Test262.Numeral.Scanner.Scanned.unique
#print axioms JsProof.Test262.Numeral.lexed_body
#print axioms JsProof.Test262.Numeral.term_iff
#print axioms JsProof.Test262.Numeral.Term.Evaluates.unique
#print axioms JsProof.Test262.Numeral.Term.Evaluates.sloppy
#print axioms JsProof.Test262.Numeral.match_iff
#print axioms JsProof.Test262.Numeral.compare_iff
#print axioms JsProof.Test262.Numeral.Compared.sloppy
#print axioms JsProof.Test262.Numeral.same_vs_strict
#print axioms JsProof.Test262.Numeral.right_iff
#print axioms JsProof.Test262.Numeral.LegalRight.sloppy
#print axioms JsProof.Test262.Numeral.missing
#print axioms JsProof.Test262.Numeral.completed_iff
#print axioms JsProof.Test262.Numeral.Completed.sloppy
#print axioms JsProof.Test262.Numeral.Runs.checked
#print axioms JsProof.Test262.Numeral.run_iff
#print axioms JsProof.Test262.Numeral.Runs.sloppy
#print axioms JsProof.Test262.Numeral.pass
#print axioms JsProof.Test262.Numeral.both
#print axioms JsProof.Test262.Numeral.admissible
#print axioms JsProof.Test262.Numeral.Direct.check_iff
#print axioms JsProof.Test262.Numeral.Direct.before_writes
#print axioms JsProof.Test262.Numeral.Direct.admitted_without_inheritance
#print axioms JsProof.Test262.Numeral.Direct.pass
