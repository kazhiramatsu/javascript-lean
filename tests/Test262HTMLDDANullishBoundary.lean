import Test262HTMLDDANullish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HTMLDDANullish.Boundary

private def admitted (r : HTMLDDANullish.Role) (s : String) : Bool := (HTMLDDANullish.propose r s).isSome

theorem excluded_arg_source : admitted .longValid r#"shouldNotThrow(source);"# = false := by kernel_rfl
theorem excluded_eval_alias : admitted .longValid r#"let e=eval;e('4 ?? 2');"# = false := by kernel_rfl
theorem excluded_two_calls : admitted .longValid r#"shouldNotThrow('1'); shouldNotThrow('2');"# = false := by kernel_rfl
theorem excluded_bad_increment : admitted .effects r#"const obj={count:0,get x(){this.count
++;return 'tested';}};false??obj.x;shouldBe(obj.count,0);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,2);"# = false := by kernel_rfl
theorem excluded_return_line : admitted .effects "const obj={count:0,get x(){this.count++;return\r\n'tested';}};false??obj.x;shouldBe(obj.count,0);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,2);" = false := by kernel_rfl
theorem excluded_getter_count : admitted .effects r#"const obj={count:0,get x(){this.count+1;return 'tested';}};false??obj.x;shouldBe(obj.count,0);null??obj.x;shouldBe(obj.count,1);obj.x??obj.x;shouldBe(obj.count,2);"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted .chains r#"shouldBe(({})?.x ?? true,true);shouldBe(null?.() ?? 7,7);shouldBe(null?.x ?? 1,1);shouldBe(({x:5})?.x ?? 2,5);shouldBe((()
=>3)?.() ?? 1,3);shouldBe(({x:4})?.[null?.a??'x'] ?? 7,4);shouldBe((()=>false)?.(null?.a??'a') ?? true,false);"# = false := by kernel_rfl
theorem excluded_broken_chain : admitted .chains r#"shouldBe(({})? .x ?? true,true);shouldBe(null?.() ?? 7,7);shouldBe(null?.x ?? 1,1);shouldBe(({x:5})?.x ?? 2,5);shouldBe((()=>3)?.() ?? 1,3);shouldBe(({x:4})?.[null?.a??'x'] ?? 7,4);shouldBe((()=>false)?.(null?.a??'a') ?? true,false);"# = false := by kernel_rfl
theorem excluded_ambiguous_assign : admitted .arithmetic r#"shouldBe(2 ** null??=4,1);shouldBe(2 | null??4,2);shouldBe(2 >>> null??4,2);shouldBe(2 < null??4,false);shouldBe(2 !== null??4,true);shouldBe(2 ** null??4,1);shouldBe(2 | null??4,2);shouldBe(2 >>> null??4,2);shouldBe(2 < null??4,false);shouldBe(2 !== null??4,true);shouldBe((void 0)??5,5);"# = false := by kernel_rfl
theorem excluded_host_alias : admitted .basicLoop r#"function testBasicCases(){shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(({} ?? 2) instanceof Object,true);shouldBe(([] ?? 2) instanceof Array,true);shouldBe(({x:1} ?? 2).x,1);shouldBe(([false] ?? 2)[0],false);shouldBe(typeof($262.valueOf ?? true),'undefined');}for(let i=0;i<1e2;i++)testBasicCases();"# = false := by kernel_rfl
theorem excluded_loop_index : admitted .basicLoop r#"function testBasicCases(){shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(null ?? 7, 7);shouldBe(({} ?? 2) instanceof Object,true);shouldBe(([] ?? 2) instanceof Array,true);shouldBe(({x:1} ?? 2).x,1);shouldBe(([false] ?? 2)[0],false);shouldBe(typeof($262.IsHTMLDDA ?? true),'undefined');}for(let i=0;i<1e2;j++)testBasicCases();"# = false := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_arg_source
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_eval_alias
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_two_calls
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_bad_increment
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_return_line
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_getter_count
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_broken_chain
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_ambiguous_assign
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_host_alias
#print axioms JsProof.Test262.HTMLDDANullish.Boundary.excluded_loop_index

end JsProof.Test262.HTMLDDANullish.Boundary
