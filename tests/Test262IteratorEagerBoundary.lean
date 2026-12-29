import Test262IteratorEager
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorEager.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorEager.lexAll s | return false
  return (IteratorEager.parse ts).isSome

theorem excluded_parameter : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(other.toString());return item%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = false := by kernel_rfl
theorem excluded_loose_gap : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return item%2= =0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = false := by kernel_rfl
theorem excluded_update : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return item%=2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(seen)=>{seen.push(seen.toString());return seen%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = false := by kernel_rfl
theorem excluded_line : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return
item%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const it=[3,5,7].values();const it=x=>x%2===1;assert.sameValue(it.every(odd),true);assert.sameValue([].values().some(q=>q),false);"# = false := by kernel_rfl
theorem excluded_template : admitted r#"assert.sameValue([2,4].values().reduce((u,v)=>`(${v}+${v})`,7),"((7+2)+4)");"# = false := by kernel_rfl
theorem excluded_escaped : admitted r#"assert.sameValue([2,4].values().reduce((u,v)=>`(\${u}+${v})`,7),"((7+2)+4)");"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"const seq=[3,4,5].values();const seen=[];const predicate=(item)=>{seen.push(item.toString());return item%2==0;};assert.sameValue(seq.find(predicate),4);assert.sameValue(seen.join(":"),"3:4");f();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_parameter
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_loose_gap
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_update
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_line
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_template
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_escaped
#print axioms JsProof.Test262.IteratorEager.Boundary.excluded_tail

end JsProof.Test262.IteratorEager.Boundary
