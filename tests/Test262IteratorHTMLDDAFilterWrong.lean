import Test262IteratorHTMLDDAFilter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDAFilter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorHTMLDDAFilter.lexAll s | none
  let c ← IteratorHTMLDDAFilter.parse ts
  return IteratorHTMLDDAFilter.check c

theorem wrong_original : checked r#"const xs=[$262.IsHTMLDDA,[]];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = some false := by kernel_rfl
theorem wrong_done : checked r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,false);assert.sameValue(out.value,undefined);"# = some false := by kernel_rfl
theorem wrong_yield : checked r#"const xs=[true];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA,1];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,false);assert.sameValue(out.value,true);"# = some false := by kernel_rfl
theorem wrong_value : checked r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[0n];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,null);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Wrong.wrong_original
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Wrong.wrong_done
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Wrong.wrong_yield
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Wrong.wrong_value

end JsProof.Test262.IteratorHTMLDDAFilter.Wrong
