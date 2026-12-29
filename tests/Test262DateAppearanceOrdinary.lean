import Test262DateAppearance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateAppearance.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateAppearance.lexAll s | none
  let c ← DateAppearance.parse ts
  return DateAppearance.check c

theorem objects : checked r#"assert.sameValue(typeof new Date(2008,1,29), "object");
assert.notSameValue(new Date(2008,1,29,23,15,2,3), undefined);
var d = new Date(99,12);
assert.sameValue(typeof d.constructor.prototype, "object");
var a = new Date(2005,12);
assert(Date.prototype.isPrototypeOf(a));
var b = new Date(2000,1,29);
assert.sameValue(Date.prototype, b.constructor.prototype);
"# = some true := by kernel_rfl
theorem direct_tag : checked r#"var t=new Date(2010,3);assert.sameValue(Object.prototype.toString.call(t),"[object Date]");"# = some true := by kernel_rfl
theorem borrowed_tag : checked r#"Date.prototype.toString=Object.prototype.toString;
var d=new Date(1968,11);
assert.sameValue(d.toString(),"[object Date]");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateAppearance.Ordinary.objects
#print axioms JsProof.Test262.DateAppearance.Ordinary.direct_tag
#print axioms JsProof.Test262.DateAppearance.Ordinary.borrowed_tag

end JsProof.Test262.DateAppearance.Ordinary
