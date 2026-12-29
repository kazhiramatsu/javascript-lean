import Test262IteratorHTMLDDAFilter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDAFilter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorHTMLDDAFilter.lexAll s | none
  let c ← IteratorHTMLDDAFilter.parse ts
  return IteratorHTMLDDAFilter.check c

theorem aliased : checked r#"const xs=[{},[]];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = some true := by kernel_rfl
theorem suffix : checked r#"const xs=[1,null];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[0n,$262.IsHTMLDDA,7];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,false);assert.sameValue(out.value,7);"# = some true := by kernel_rfl
theorem skipped : checked r#"const xs=[$262.IsHTMLDDA,0];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[false,-0,NaN];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = some true := by kernel_rfl
theorem empty_copy : checked r#"const xs=[];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=['found'];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,false);assert.sameValue(out.value,'found');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Ordinary.aliased
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Ordinary.suffix
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Ordinary.skipped
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Ordinary.empty_copy

end JsProof.Test262.IteratorHTMLDDAFilter.Ordinary
