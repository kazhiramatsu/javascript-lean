import Test262IteratorLive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLive.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorLive.lexAll s | none
  let c ← IteratorLive.parse ts
  return IteratorLive.check c

theorem fixed_next : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);src.next=()=>({done:true,value:9});let pair=w.next();assert.sameValue(pair.done,false);assert.sameValue(pair.value,4);"# = some true := by kernel_rfl
theorem moving_return : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let pair=w.return(6);assert.sameValue(pair.done,true);assert.sameValue(pair.value,'prior');src.return=()=>{throw new Error();};assert.throws(Error,()=>w.return());src.return=null;pair=w.return(8);assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = some true := by kernel_rfl
theorem return_write : checked r#"class Items{next(){if(this.closed)return {done:true,value:undefined};return {done:false,value:4};}return(value){assert.sameValue(arguments.length,0);this.closed=true;return {done:true,value:17};}}const src=new Items();const w=Iterator.from(src);let pair=w.return(9);assert.sameValue(pair.done,true);assert.sameValue(pair.value,17);assert.sameValue(src.closed,true);pair=w.next();assert.sameValue(pair.done,true);assert.sameValue(pair.value,undefined);"# = some true := by kernel_rfl
theorem ordinary_arity : checked r#"const src={next(value){assert.sameValue(arguments.length,0);return {done:false,value};}};const w=Iterator.from.call(false,src);let pair=w.next(8);assert.sameValue(pair.done,false);assert.sameValue(pair.value,undefined);"# = some true := by kernel_rfl
theorem pattern_read : checked r#"const src={next:()=>({done:false,value:4}),return:(value='prior')=>({done:true,value}),};const w=Iterator.from(src);let {done,value}=w.next();assert.sameValue(done,false);assert.sameValue(value,4);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorLive.Ordinary.fixed_next
#print axioms JsProof.Test262.IteratorLive.Ordinary.moving_return
#print axioms JsProof.Test262.IteratorLive.Ordinary.return_write
#print axioms JsProof.Test262.IteratorLive.Ordinary.ordinary_arity
#print axioms JsProof.Test262.IteratorLive.Ordinary.pattern_read

end JsProof.Test262.IteratorLive.Ordinary
