import Test262HTMLDDANullish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HTMLDDANullish.Wrong

private def checked := HTMLDDANullish.inspect

theorem double_access : checked .effects r#"const obj={count:0,get x(){this.count++;return 'tested';}};false??obj.x;shouldBe(obj.count,0);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,3);"# = some false := by kernel_rfl
theorem short_circuit : checked .effects r#"const obj={count:0,get x(){this.count++;return 'tested';}};false??obj.x;shouldBe(obj.count,1);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,2);"# = some false := by kernel_rfl
theorem missing_error : checked .longAfter r#"shouldThrowSyntaxError('1 && (2 ?? 3)');"# = some false := by kernel_rfl
theorem wrong_error : checked .longValid r#"shouldNotThrow('3 || 9 ?? 8');"# = some false := by kernel_rfl
theorem unfinished : checked .longBefore r#"shouldThrowSyntaxError('1 ??');"# = some false := by kernel_rfl
theorem eval_name : checked .longValid r#"shouldNotThrow('f()');"# = some false := by kernel_rfl
theorem host_nullish : checked .basicLoop r#"function testBasicCases(){shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(({} ?? 2) instanceof Object,true);shouldBe(([] ?? 2) instanceof Array,true);shouldBe(({x:1} ?? 2).x,1);shouldBe(([false] ?? 2)[0],false);shouldBe(typeof($262.IsHTMLDDA ?? true),'boolean');}for(let i=0;i<1e2;i++)testBasicCases();"# = some false := by kernel_rfl
theorem argument_result : checked .chains r#"shouldBe(({})?.x ?? true,true);shouldBe(null?.() ?? 7,7);shouldBe(null?.x ?? 1,1);shouldBe(({x:5})?.x ?? 2,5);shouldBe((()=>3)?.() ?? 1,3);shouldBe(({x:4})?.[null?.a??'x'] ?? 7,4);shouldBe((()=>false)?.(null?.a??'a') ?? true,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDANullish.Wrong.double_access
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.short_circuit
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.missing_error
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.wrong_error
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.unfinished
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.eval_name
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.host_nullish
#print axioms JsProof.Test262.HTMLDDANullish.Wrong.argument_result

end JsProof.Test262.HTMLDDANullish.Wrong
