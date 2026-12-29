import Test262IteratorLive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLive.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorLive.lexAll s | none
  let c ← IteratorLive.parse ts
  return IteratorLive.check c

theorem wrong_current : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);src.next=()=>({done:true,value:9});let pair=w.next();assert.sameValue(pair.done,false);assert.sameValue(pair.value,9);"# = some false := by kernel_rfl
theorem wrong_default : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,6);"# = some false := by kernel_rfl
theorem wrong_length : checked r#"class Items{next(){if(this.closed)return {done:true,value:undefined};return {done:false,value:4};}return(value){assert.sameValue(arguments.length,1);this.closed=true;return {done:true,value:17};}}const src=new Items();const w=Iterator.from(src);let pair=w.return(9);assert.sameValue(pair.done,true);assert.sameValue(pair.value,17);assert.sameValue(src.closed,true);pair=w.next();assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = some false := by kernel_rfl
theorem wrong_state : checked r#"class Items{next(){if(this.closed)return {done:true,value:undefined};return {done:false,value:4};}return(value){assert.sameValue(arguments.length,0);this.closed=true;return {done:true,value:17};}}const src=new Items();const w=Iterator.from(src);let pair=w.return(9);assert.sameValue(pair.done,true);assert.sameValue(pair.value,17);assert.sameValue(src.closed,false);pair=w.next();assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = some false := by kernel_rfl
theorem wrong_kind : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');src.return=()=>{throw new Error();};assert.throws(TypeError,()=>w.return());src.return=null;pair=w.return(8);assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = some false := by kernel_rfl
theorem wrong_late : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');src.return=()=>{throw new Error();};assert.throws(Error,()=>w.return());src.return=null;pair=w.return(8);assert.sameValue(pair.done,true);assert.sameValue(pair.value,8);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_current
#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_default
#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_length
#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_state
#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_kind
#print axioms JsProof.Test262.IteratorLive.Wrong.wrong_late

end JsProof.Test262.IteratorLive.Wrong
