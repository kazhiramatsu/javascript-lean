import Test262AsiReport
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 35000
set_option maxHeartbeats 5200000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Asi.Cases

def passes (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some p := parse ts | return false
  return check p

theorem case_at_end : passes r#"var x = 7"# = true := by kernel_rfl

theorem case_adjacent : passes r#"{ 42 } 8"# = true := by kernel_rfl

theorem case_split_label : passes r#"{a:
8} 9"# = true := by kernel_rfl

theorem case_empty : passes r#";;3;;;
;
4"# = true := by kernel_rfl

theorem case_block_break : passes r#"{ 1
2
3 }"# = true := by kernel_rfl

theorem case_at_brace : passes r#"if(false){x=2}else {var x=-5} assert.sameValue(x,-5)"# = true := by kernel_rfl

theorem case_uninit : passes r#"var x
x=99
assert.sameValue(x,99)"# = true := by kernel_rfl

theorem case_comma : passes r#"var x
,y=2
assert.sameValue(y,2)"# = true := by kernel_rfl

theorem case_eq_continues : passes r#"var
x
=2
assert.sameValue(x,2)"# = true := by kernel_rfl

theorem case_postfix : passes r#"var x=1,y=x++
assert.sameValue(y,1)
assert.sameValue(x,2)"# = true := by kernel_rfl

theorem case_prefix_inc : passes r#"var x=2,y=4
x
++
y
assert.sameValue(x,2)
assert.sameValue(y,5)"# = true := by kernel_rfl

theorem case_prefix_dec : passes r#"var x=3,y=1
x/*
*/--y
assert.sameValue(x,3)
assert.sameValue(y,0)"# = true := by kernel_rfl

theorem case_unary : passes r#"var x=1,z= x
+
+
+
x
assert.sameValue(z,2)"# = true := by kernel_rfl

theorem case_lhs : passes r#"var x=1,y=0
x += 1"# = false := by kernel_rfl

theorem case_shortcircuit : passes r#"var x=0
false && ++x
assert.sameValue(x,0)"# = true := by kernel_rfl

theorem case_bit : passes r#"var y = 0
if ((y!==2)&(++y!==1)) {throw new Test262Error('unexpected')}
assert.sameValue(y,1)"# = true := by kernel_rfl

theorem case_branch : passes r#"var x=0
if(false) x=3
else x=-8
if(x!==-8) {throw new Test262Error('bad')}"# = true := by kernel_rfl

theorem case_single : passes r#"var x=0; if(false);
x=3
assert.sameValue(x,3)"# = true := by kernel_rfl

theorem case_local : passes r#"assert.throws(ReferenceError,function(){var x
y})"# = true := by kernel_rfl

theorem case_for_break : passes r#"for (;;
){break}"# = true := by kernel_rfl

theorem case_for_fail : passes r#"for(false
;false
;false
){throw new Test262Error('bad')}"# = true := by kernel_rfl

theorem case_count : passes r#"var x=0;for(var i=0;i<=2;i++) { ++x } assert.sameValue(x,3)"# = true := by kernel_rfl

theorem case_repeat : passes r#"var x=0; do { x++ } while (false) assert.sameValue(x,1)"# = true := by kernel_rfl

theorem case_nested : passes r#"var x=0; do do do ; while(x) while(x) while(x) x=7
assert.sameValue(x,7)"# = true := by kernel_rfl

theorem case_jump_break : passes r#"var x=9; label1:for(;;){for(;;){break label1} x=10} assert.sameValue(x,9)"# = true := by kernel_rfl

theorem case_jump_line : passes r#"var x=9; label2:for(var i=0;i<=0;i++){for(;;){break
label2} x=10} assert.sameValue(x,10)"# = true := by kernel_rfl

theorem case_jump_next : passes r#"var y=0; label1:for(var i=0;i<=1;i++){for(var j=0;j<=1;j++) {if(j===0){continue label1}else {y=4}}}assert.sameValue(y,0)"# = true := by kernel_rfl

theorem case_jump_lf : passes r#"var y=0; label2:for(var i=0;i<=1;i++){for(var j=0;j<=1;j++) {if(j===0){continue
label2}else {y=4}}}assert.sameValue(y,4)"# = true := by kernel_rfl

theorem case_same_line : passes r#"1 2"# = false := by kernel_rfl

theorem case_no_body : passes r#"if(false)"# = false := by kernel_rfl

theorem case_no_body_newline : passes r#"if(false)
"# = false := by kernel_rfl

theorem case_no_separator : passes r#"for(false
false;false) {break}"# = false := by kernel_rfl

theorem case_missing_second : passes r#"for(false;false
false){break}"# = false := by kernel_rfl

theorem case_insert_empty : passes r#"do
while(false)"# = false := by kernel_rfl

theorem case_unknown_label : passes r#"for(;;){break label2}"# = false := by kernel_rfl

theorem case_misplaced : passes r#"break"# = false := by kernel_rfl

theorem case_adjacent_update : passes r#"var x=2,y=4;x ++y"# = false := by kernel_rfl

theorem case_bad_throw : passes r#"if(false)throw
new Test262Error('ignored')"# = false := by kernel_rfl

theorem case_local_exists : passes r#"assert.throws(ReferenceError,function(){var x
x})"# = false := by kernel_rfl

theorem case_undeclared : passes r#"var x=1; y=2"# = false := by kernel_rfl

theorem case_continue_unbounded : passes r#"for(;;){continue;}"# = false := by kernel_rfl

theorem case_tail : passes r#"{1} 2 }
"# = false := by kernel_rfl

theorem case_call_continues : passes r#"var x=1; x
(2)"# = false := by kernel_rfl

theorem case_bracket_continues : passes r#"var x=1; x
[2]"# = false := by kernel_rfl

theorem case_trailing_operator : passes r#"1
+"# = false := by kernel_rfl

theorem case_duplicate_label : passes r#"label1:for(;;){label1:for(;;){break}break}"# = false := by kernel_rfl

theorem case_failure : passes r#"if(true)throw new Test262Error('intentional')"# = false := by kernel_rfl

theorem case_wrong : passes r#"var x=7
assert.sameValue(x,8)"# = false := by kernel_rfl

end JsProof.Test262.Asi.Cases

#print axioms JsProof.Test262.Asi.Scan.scan_sound
#print axioms JsProof.Test262.Asi.Scan.Scanned.covered
#print axioms JsProof.Test262.Asi.Scan.Scanned.unique
#print axioms JsProof.Test262.Asi.scanned
#print axioms JsProof.Test262.Asi.ended
#print axioms JsProof.Test262.Asi.Ended.computed
#print axioms JsProof.Test262.Asi.ending_iff
#print axioms JsProof.Test262.Asi.mandatory_written
#print axioms JsProof.Test262.Asi.stored
#print axioms JsProof.Test262.Asi.other
#print axioms JsProof.Test262.Asi.increment
#print axioms JsProof.Test262.Asi.short
#print axioms JsProof.Test262.Asi.Read.restricted_update
#print axioms JsProof.Test262.Asi.hoisted
#print axioms JsProof.Test262.Asi.no_empty_insertion
#print axioms JsProof.Test262.Asi.empty_requires_separator
#print axioms JsProof.Test262.Asi.exit_preserved
#print axioms JsProof.Test262.Asi.explicit_undefined
#print axioms JsProof.Test262.Asi.stopped
#print axioms JsProof.Test262.Asi.kept
#print axioms JsProof.Test262.Asi.reference_error
#print axioms JsProof.Test262.Asi.check_same
#print axioms JsProof.Test262.Asi.loop_sound
#print axioms JsProof.Test262.Asi.Loops.enough
#print axioms JsProof.Test262.Asi.Loops.unique
#print axioms JsProof.Test262.Asi.break_skips
#print axioms JsProof.Test262.Asi.propagate
#print axioms JsProof.Test262.Asi.sound
#print axioms JsProof.Test262.Asi.verified
#print axioms JsProof.Test262.Asi.pass
#print axioms JsProof.Test262.Asi.Cases.case_at_end
#print axioms JsProof.Test262.Asi.Cases.case_adjacent
#print axioms JsProof.Test262.Asi.Cases.case_split_label
#print axioms JsProof.Test262.Asi.Cases.case_empty
#print axioms JsProof.Test262.Asi.Cases.case_block_break
#print axioms JsProof.Test262.Asi.Cases.case_at_brace
#print axioms JsProof.Test262.Asi.Cases.case_uninit
#print axioms JsProof.Test262.Asi.Cases.case_comma
#print axioms JsProof.Test262.Asi.Cases.case_eq_continues
#print axioms JsProof.Test262.Asi.Cases.case_postfix
#print axioms JsProof.Test262.Asi.Cases.case_prefix_inc
#print axioms JsProof.Test262.Asi.Cases.case_prefix_dec
#print axioms JsProof.Test262.Asi.Cases.case_unary
#print axioms JsProof.Test262.Asi.Cases.case_lhs
#print axioms JsProof.Test262.Asi.Cases.case_shortcircuit
#print axioms JsProof.Test262.Asi.Cases.case_bit
#print axioms JsProof.Test262.Asi.Cases.case_branch
#print axioms JsProof.Test262.Asi.Cases.case_single
#print axioms JsProof.Test262.Asi.Cases.case_local
#print axioms JsProof.Test262.Asi.Cases.case_for_break
#print axioms JsProof.Test262.Asi.Cases.case_for_fail
#print axioms JsProof.Test262.Asi.Cases.case_count
#print axioms JsProof.Test262.Asi.Cases.case_repeat
#print axioms JsProof.Test262.Asi.Cases.case_nested
#print axioms JsProof.Test262.Asi.Cases.case_jump_break
#print axioms JsProof.Test262.Asi.Cases.case_jump_line
#print axioms JsProof.Test262.Asi.Cases.case_jump_next
#print axioms JsProof.Test262.Asi.Cases.case_jump_lf
#print axioms JsProof.Test262.Asi.Cases.case_same_line
#print axioms JsProof.Test262.Asi.Cases.case_no_body
#print axioms JsProof.Test262.Asi.Cases.case_no_body_newline
#print axioms JsProof.Test262.Asi.Cases.case_no_separator
#print axioms JsProof.Test262.Asi.Cases.case_missing_second
#print axioms JsProof.Test262.Asi.Cases.case_insert_empty
#print axioms JsProof.Test262.Asi.Cases.case_unknown_label
#print axioms JsProof.Test262.Asi.Cases.case_misplaced
#print axioms JsProof.Test262.Asi.Cases.case_adjacent_update
#print axioms JsProof.Test262.Asi.Cases.case_bad_throw
#print axioms JsProof.Test262.Asi.Cases.case_local_exists
#print axioms JsProof.Test262.Asi.Cases.case_undeclared
#print axioms JsProof.Test262.Asi.Cases.case_continue_unbounded
#print axioms JsProof.Test262.Asi.Cases.case_tail
#print axioms JsProof.Test262.Asi.Cases.case_call_continues
#print axioms JsProof.Test262.Asi.Cases.case_bracket_continues
#print axioms JsProof.Test262.Asi.Cases.case_trailing_operator
#print axioms JsProof.Test262.Asi.Cases.case_duplicate_label
#print axioms JsProof.Test262.Asi.Cases.case_failure
#print axioms JsProof.Test262.Asi.Cases.case_wrong
#print axioms JsProof.Test262.Asi.directive
#print axioms JsProof.Test262.Asi.undefined_overrides
#print axioms JsProof.Test262.Asi.agrees
#print axioms JsProof.Test262.Asi.reports
