import Test262Update
import Test262Reflexivity

/-!
Synthetic examples. Pinned files are left to the CI replay.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Update.run
#print axioms JsProof.Objects.Update.commit_iff
#print axioms JsProof.Objects.Update.run_iff
#print axioms JsProof.Objects.Update.Executes.unique
#print axioms JsProof.Objects.Update.normal_iff
#print axioms JsProof.Objects.Update.read_failed
#print axioms JsProof.Objects.Update.conversion_failed
#print axioms JsProof.Objects.Update.write_failed
#print axioms JsProof.Objects.Update.paired
#print axioms JsProof.Objects.Update.agrees
#print axioms JsProof.Objects.Update.bigint
#print axioms JsProof.Objects.Update.number
#print axioms JsProof.Objects.Update.abrupt_same
#print axioms JsProof.Test262.Update.lexAll
#print axioms JsProof.Test262.Update.parse
#print axioms JsProof.Test262.Update.Program.check
#print axioms JsProof.Test262.Update.Read.postfix_same_line
#print axioms JsProof.Test262.Update.function_invalid
#print axioms JsProof.Test262.Update.retain_first
#print axioms JsProof.Test262.Update.trim_first
#print axioms JsProof.Test262.Update.malformed_numeric
#print axioms JsProof.Test262.Update.function_to_number
#print axioms JsProof.Test262.Update.function_call
#print axioms JsProof.Test262.Update.all_representations
#print axioms JsProof.Test262.Update.owner
#print axioms JsProof.Test262.Update.read_slot
#print axioms JsProof.Test262.Update.write_slot
#print axioms JsProof.Test262.Update.duplicate_var
#print axioms JsProof.Test262.Update.prepare_fresh
#print axioms JsProof.Test262.Update.evaluate_iff
#print axioms JsProof.Test262.Update.eval_iff
#print axioms JsProof.Test262.Update.init_iff
#print axioms JsProof.Test262.Update.step_iff
#print axioms JsProof.Test262.Update.execute_iff
#print axioms JsProof.Test262.Update.run_iff
#print axioms JsProof.Test262.Update.Executed.unique
#print axioms JsProof.Test262.Update.Executed.focus
#print axioms JsProof.Test262.Update.Executed.check
#print axioms JsProof.Test262.Update.check_iff
#print axioms JsProof.Test262.Update.pass

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

theorem data_member : accepted
    "var base={sub:[null,{a:-0x2aaan}]}; assert.sameValue(base.sub[1].a--,-10922n); assert.sameValue(base.sub[1].a,-10923n);" =
    true := by kernel_rfl

theorem numeric_rounding : accepted
    "var k=new Number(-1.3); if (++k !== -1.3+1) {throw new Test262Error('bad'+(++k));}" =
    true := by kernel_rfl

theorem negative_zero : accepted
    "var k='-0'; var old=k++; assert.sameValue(old,-0); assert.sameValue(k,1);" =
    true := by kernel_rfl

theorem functions : accepted
    "var m=function(){return 37}; if (isNaN(--m) !== true) {throw new Test262Error('bad');}" =
    true := by kernel_rfl

theorem mixed : accepted
    "var k=new String('6'); this.k--; assert.sameValue(--\nk,4); var k = {}; k++; assert.sameValue(k,NaN);" =
    true := by kernel_rfl

theorem property : accepted
    "var item=new Object(); item.x=4; if ((item.x)++ !== 4) {throw new Test262Error('old');} else {if (item.x !== 4+1) {throw new Test262Error('new');}}" =
    true := by kernel_rfl

theorem nestedParens : accepted
    "var k=new Number('-3'); ((k))++; assert.sameValue(k,-2);" =
    true := by kernel_rfl

theorem wrong_post : accepted
    "var t=5; assert.sameValue(t++,6);" = false := by kernel_rfl

theorem wrong_assignment : accepted
    "var t=5; this.t--; assert.sameValue(t,5);" = false := by kernel_rfl

theorem newline : accepted
    "var t=5; assert.sameValue(t/*\n*/++,5);" = false := by kernel_rfl

theorem missing : accepted
    "var a={}; assert.sameValue(++a.key,NaN);" = false := by kernel_rfl

theorem split_dec : accepted
    "var t=5; - -t; assert.sameValue(t,4);" = false := by kernel_rfl

theorem invalid_hex : accepted
    "var t=0xn; t++; assert.sameValue(t,1n);" = false := by kernel_rfl
end JsProof.Test262.Update
