import Test262IteratorLive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLive.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorLive.lexAll s | return false
  return (IteratorLive.parse ts).isSome

theorem excluded_immutable : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);const pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');src.return=()=>{throw new Error();};assert.throws(Error,()=>w.return());src.return=null;pair=w.return(8);assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let src=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');src.return=()=>{throw new Error();};assert.throws(Error,()=>w.return());src.return=null;pair=w.return(8);assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(other);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');"# = false := by kernel_rfl
theorem excluded_wrong_binding : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(unseen.value,'prior');"# = false := by kernel_rfl
theorem excluded_inherited : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);assert.sameValue(src.toString,undefined);"# = false := by kernel_rfl
theorem excluded_arrow_line : admitted r#"const src={next:()
=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);src.next=()=>({done:true,value:9});let pair=w.next();assert.sameValue(pair.done,false);assert.sameValue(pair.value,4);"# = false := by kernel_rfl
theorem excluded_split_identity : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);assert.sameValue(src ! == w,true);"# = false := by kernel_rfl
theorem excluded_unknown_body : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);src.return=()=>{hello();};"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');x();"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_immutable
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_duplicate
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_inherited
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_arrow_line
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_split_identity
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_unknown_body
#print axioms JsProof.Test262.IteratorLive.Boundary.excluded_extra

end JsProof.Test262.IteratorLive.Boundary
