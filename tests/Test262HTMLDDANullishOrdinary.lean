import Test262HTMLDDANullish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HTMLDDANullish.Ordinary

private def checked := HTMLDDANullish.inspect

theorem observes_count : checked .effects r#"const obj={count:0,get x(){this.count++;return 'tested';}};false??obj.x;shouldBe(obj.count,0);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,2);"# = some true := by kernel_rfl
theorem grouped_call : checked .longValid r#"shouldNotThrow('(1 ?? (2 || 3)) && 4');"# = some true := by kernel_rfl
theorem mixed_rhs : checked .longBefore r#"shouldThrowSyntaxError('1 ?? (2 || 3) && 4');"# = some true := by kernel_rfl
theorem chain_fields : checked .chains r#"shouldBe(({})?.x ?? true,true);shouldBe(null?.() ?? 7,7);shouldBe(null?.x ?? 1,1);shouldBe(({x:5})?.x ?? 2,5);shouldBe((()=>3)?.() ?? 1,3);shouldBe(({x:4})?.[null?.a??'x'] ?? 7,4);shouldBe((()=>false)?.(null?.a??'a') ?? true,false);"# = some true := by kernel_rfl
theorem retained_host : checked .basicLoop r#"function testBasicCases(){shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(({} ?? 2) instanceof Object,true);shouldBe(([] ?? 2) instanceof Array,true);shouldBe(({x:1} ?? 2).x,1);shouldBe(([false] ?? 2)[0],false);shouldBe(typeof($262.IsHTMLDDA ?? true),'undefined');}for(let i=0;i<1e2;i++)testBasicCases();"# = some true := by kernel_rfl
theorem probe_value : checked .arithmetic r#"shouldBe(2 ** null??4,1);shouldBe(2 | null??4,2);shouldBe(2 >>> null??4,2);shouldBe(2 < null??4,false);shouldBe(2 !== null??4,true);shouldBe(2 ** null??4,1);shouldBe(2 | null??4,2);shouldBe(2 >>> null??4,2);shouldBe(2 < null??4,false);shouldBe(2 !== null??4,true);shouldBe((void 0)??5,5);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.observes_count
#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.grouped_call
#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.mixed_rhs
#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.chain_fields
#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.retained_host
#print axioms JsProof.Test262.HTMLDDANullish.Ordinary.probe_value

end JsProof.Test262.HTMLDDANullish.Ordinary
