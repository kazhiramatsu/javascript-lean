import Test262IteratorHTMLDDAFilter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorHTMLDDAFilter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorHTMLDDAFilter.lexAll s | return false
  return (IteratorHTMLDDAFilter.parse ts).isSome

theorem excluded_spread : admitted r#"const xs=[1];for(const elem of [. . .xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(ys.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_before : admitted r#"const xs=[1];for(const elem of [...ys].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const xs=[1];for(const xs of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_callback : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>elem)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg/*
*/=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_skipped_done : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.value,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=xs.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(out.value,undefined);"# = false := by kernel_rfl
theorem excluded_changed_result : admitted r#"const xs=[1];for(const elem of [...xs].values().filter(test=>test)){assert.sameValue(xs.shift(),elem);}const ys=[$262.IsHTMLDDA];const out=ys.values().filter(arg=>arg).next();assert.sameValue(out.done,true);assert.sameValue(ys.value,undefined);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_spread
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_before
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_callback
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_skipped_done
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.IteratorHTMLDDAFilter.Boundary.excluded_changed_result

end JsProof.Test262.IteratorHTMLDDAFilter.Boundary
