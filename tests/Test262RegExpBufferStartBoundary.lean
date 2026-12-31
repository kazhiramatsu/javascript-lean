import Test262RegExpBufferStart
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferStart.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpBufferStart.lexAll s | return false
  return (RegExpBufferStart.parse ts).isSome

theorem excluded_leak : admitted r#"var re = /\Aq/uy;
q.lastIndex = 2;
assert(!re.test("qqq"),"before");
re.lastIndex = 0;
assert(re.test("qqq"),"after");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var re = /\Aq/uy;
re.lastIndex = 2;
assert(!re.test("qqq"),"before");
re.lastIndex = 0;
assert(re.test("qqq"),"after");re.lastIndex = 2;"# = false := by kernel_rfl
theorem excluded_rebind : admitted r#"let re = /\Aq/uy;
re.lastIndex = 2;
assert(!re.test("qqq"),"before");
re.lastIndex = 0;
assert(re.test("qqq"),"after");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(subject.replace(/\Aq/vmg,"a"),"a\nq","one");"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"assert.sameValue("q\nq".replace(/\Aq/vmg,()=> "a"),"a\nq","one");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferStart.Boundary.excluded_leak
#print axioms JsProof.Test262.RegExpBufferStart.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBufferStart.Boundary.excluded_rebind
#print axioms JsProof.Test262.RegExpBufferStart.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpBufferStart.Boundary.excluded_callback

end JsProof.Test262.RegExpBufferStart.Boundary
