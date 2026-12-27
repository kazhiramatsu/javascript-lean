import Test262Reflexivity
import Test262BindingCorrect

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.match.sparseCases false

namespace JsProof.Test262.Destructuring.Controls

-- Even a deliberate assertion failure requires a successful parse.
def checked (helpers : Bool) (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let some p := parse ts | none
  return p.check helpers

theorem assert_boolean : checked false r#"let [hit] = [true]; assert(hit);"# = some true := by kernel_rfl

theorem assert_number : checked false r#"let [hit] = [1]; assert(hit);"# = some false := by kernel_rfl

theorem assert_object : checked false r#"let [hit] = [{}]; assert(hit);"# = some false := by kernel_rfl

theorem hole_default : checked false r#"let [first = 7, second = 8] = [, null]; assert.sameValue(first,7); assert.sameValue(second,null);"# = some true := by kernel_rfl

theorem null_not_missing : checked false r#"let [x=7] = [null]; assert.sameValue(x,7);"# = some false := by kernel_rfl

theorem tdz : checked false r#"assert.throws(ReferenceError,function(){const [x=y,y] = [];});"# = some true := by kernel_rfl

theorem earlier : checked false r#"const [x=2,y=x] = []; assert.sameValue(y,2);"# = some true := by kernel_rfl

theorem var_initialized : checked false r#"var [x=y,y=4] = []; assert.sameValue(x,undefined); assert.sameValue(y,4);"# = some true := by kernel_rfl

theorem wrong_outer : checked false r#"var [x=y,y=4] = []; assert.sameValue(x,4);"# = some false := by kernel_rfl

theorem computed_throw : checked false r#"function explode(){ throw new RangeError(); } assert.throws(RangeError,function(){var {[explode()]: v}={};});"# = some true := by kernel_rfl

theorem close_normal : checked false r#"var hits=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:2,done:false};},return:function(){hits+=1;return {};}};}; const [x]=it; assert.sameValue(hits,1); assert.sameValue(x,2);"# = some true := by kernel_rfl

theorem no_close_done : checked false r#"var hits=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:2,done:true};},return:function(){hits+=1;return {};}};}; let [x=9]=it; assert.sameValue(hits,0); assert.sameValue(x,9);"# = some true := by kernel_rfl

theorem no_close_step : checked false r#"var hits=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){throw new TypeError();},return:function(){hits+=1;return {};}};}; assert.throws(TypeError,function(){let [x]=it;}); assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem close_default : checked false r#"var hits=0; var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){hits+=1;return {};}};}; assert.throws(ReferenceError,function(){let [x=absent]=it;}); assert.sameValue(hits,1);"# = some true := by kernel_rfl

theorem resolve_error : checked false r#"var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){throw new TypeError();}};}; assert.throws(ReferenceError,function(){let [x=missing]=it;});"# = some true := by kernel_rfl

theorem return_throws : checked false r#"var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:1,done:false};},return:function(){throw new TypeError();}};}; assert.throws(TypeError,function(){let [x]=it;});"# = some true := by kernel_rfl

theorem invalid_return : checked false r#"var it={}; it[Symbol.iterator]=function(){return {next:function(){return {value:1,done:false};},return:function(){return null;}};}; assert.throws(TypeError,function(){let []=it;});"# = some true := by kernel_rfl

theorem elide_getter : checked false r#"var item=Object.defineProperty({},'value',{get:function(){throw new TypeError();}}); var it={}; it[Symbol.iterator]=function(){return {next:function(){return item;}};}; let [,]=it; assert.sameValue(item,item);"# = some true := by kernel_rfl

theorem fetch_getter : checked false r#"var item=Object.defineProperty({},'value',{get:function(){throw new TypeError();}}); var it={}; it[Symbol.iterator]=function(){return {next:function(){return item;}};}; assert.throws(TypeError,function(){let [x]=it;});"# = some true := by kernel_rfl

theorem generator_close : checked false r#"var count=0; var it=function*(){count+=1;yield;count+=1;}(); const [v=1]=it; it.next(); assert.sameValue(count,1); assert.sameValue(v,1);"# = some true := by kernel_rfl

theorem generator_finish : checked false r#"var count=0; var it=function*(){count+=1;yield;count+=1;}(); const [...xs]=it; assert.sameValue(count,2); assert.compareArray(xs,[undefined]);"# = some true := by kernel_rfl

theorem generator_skips_body : checked false r#"var count=0; function* f([x]){count+=1;} f([1]); assert.sameValue(count,0);"# = some true := by kernel_rfl

theorem generator_parameters_now : checked false r#"function* f([{}]){} assert.throws(TypeError,function(){f([null]);});"# = some true := by kernel_rfl

theorem getter_returns_private : checked false r#"var count=0; class K { #read([v]){assert.sameValue(v,6); count+=1;} get read(){return this.#read;} } new K().read([6]); assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem static_generator : checked false r#"var count=0; class K { static *#load({x}={x:7}){ assert.sameValue(x,7); count+=1;} static get load(){return this.#load;} } K.load().next(); assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem shadow_receiver : checked false r#"class Q{ read({o=x}){} } var o=new Q(); assert.throws(ReferenceError,function(){o.read({});});"# = some true := by kernel_rfl

theorem mismatched_expectation : checked false r#"function* f([{}]){} assert.throws(ReferenceError,function(){f([null]);});"# = some false := by kernel_rfl

theorem fresh_array : checked false r#"var src=[2,3]; const [...out]=src; assert.notSameValue(src,out); assert.compareArray(out,[2,3]);"# = some true := by kernel_rfl

theorem wrong_identity : checked false r#"var src=[2,3]; const [...out]=src; assert.sameValue(src,out);"# = some false := by kernel_rfl

theorem unicode_item : checked false r#"var [a,b]='🌸b'; assert.sameValue(a,'🌸'); assert.sameValue(b,'b');"# = some true := by kernel_rfl

theorem gives_name : checked false r#"var [foo=()=>{},bar=(0,function(){})]=[]; assert.sameValue(foo.name,'foo'); assert.sameValue(bar.name,'');"# = some true := by kernel_rfl

theorem wrong_name : checked false r#"var [foo=function bar(){}]=[]; assert.sameValue(foo.name,'foo');"# = some false := by kernel_rfl

theorem clash : checked false r#"var calls=0; var obj=Object.defineProperty({},'a',{get:function(){calls+=1;}}); var obj={read({}){assert.sameValue(calls,0);}}; obj.read(obj);"# = some true := by kernel_rfl

theorem catch_binding : checked false r#"var hit=false; try{throw [7];}catch([n]){assert.sameValue(n,7);hit=true;} assert(hit);"# = some true := by kernel_rfl

theorem for_once : checked false r#"var n=0; for(let {v}={v:6};n<1;){assert.sameValue(v,6);n+=1;} assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem for_of : checked false r#"var n=0; for(let {v} of [{v:6}]){assert.sameValue(v,6);n+=1;} assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem wrong_loop : checked false r#"var n=0; for(let {v} of [{v:6}]){assert.sameValue(v,6);n+=1;} assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem copy_value : checked true r#"var calls=0; var {...dest}={get x(){calls+=1;return 9;}}; assert.sameValue(calls,1); verifyProperty(dest,'x',{enumerable:true,writable:true,configurable:true,value:9}); assert.sameValue(dest.x,undefined);"# = some true := by kernel_rfl

theorem blocked_getter : checked true r#"var calls=0; var {value,...rest}={get value(){calls+=1;return 2;}}; assert.sameValue(calls,1); assert.sameValue(rest.value,undefined);"# = some true := by kernel_rfl

theorem hidden : checked true r#"var a={b:4}; Object.defineProperty(a,'secret',{value:6,enumerable:false}); var {...r}=a; assert.sameValue(r.secret,undefined); verifyProperty(r,'b',{enumerable:true,writable:true,configurable:true,value:4});"# = some true := by kernel_rfl

theorem wrong_descriptor : checked true r#"const {...r}={item:7}; verifyProperty(r,'item',{enumerable:true,writable:true,configurable:true,value:1});"# = some false := by kernel_rfl

end JsProof.Test262.Destructuring.Controls

#print axioms JsProof.Test262.Destructuring.Controls.assert_boolean
#print axioms JsProof.Test262.Destructuring.Controls.assert_number
#print axioms JsProof.Test262.Destructuring.Controls.assert_object
#print axioms JsProof.Test262.Destructuring.Controls.hole_default
#print axioms JsProof.Test262.Destructuring.Controls.null_not_missing
#print axioms JsProof.Test262.Destructuring.Controls.tdz
#print axioms JsProof.Test262.Destructuring.Controls.earlier
#print axioms JsProof.Test262.Destructuring.Controls.var_initialized
#print axioms JsProof.Test262.Destructuring.Controls.wrong_outer
#print axioms JsProof.Test262.Destructuring.Controls.computed_throw
#print axioms JsProof.Test262.Destructuring.Controls.close_normal
#print axioms JsProof.Test262.Destructuring.Controls.no_close_done
#print axioms JsProof.Test262.Destructuring.Controls.no_close_step
#print axioms JsProof.Test262.Destructuring.Controls.close_default
#print axioms JsProof.Test262.Destructuring.Controls.resolve_error
#print axioms JsProof.Test262.Destructuring.Controls.return_throws
#print axioms JsProof.Test262.Destructuring.Controls.invalid_return
#print axioms JsProof.Test262.Destructuring.Controls.elide_getter
#print axioms JsProof.Test262.Destructuring.Controls.fetch_getter
#print axioms JsProof.Test262.Destructuring.Controls.generator_close
#print axioms JsProof.Test262.Destructuring.Controls.generator_finish
#print axioms JsProof.Test262.Destructuring.Controls.generator_skips_body
#print axioms JsProof.Test262.Destructuring.Controls.generator_parameters_now
#print axioms JsProof.Test262.Destructuring.Controls.getter_returns_private
#print axioms JsProof.Test262.Destructuring.Controls.static_generator
#print axioms JsProof.Test262.Destructuring.Controls.shadow_receiver
#print axioms JsProof.Test262.Destructuring.Controls.mismatched_expectation
#print axioms JsProof.Test262.Destructuring.Controls.fresh_array
#print axioms JsProof.Test262.Destructuring.Controls.wrong_identity
#print axioms JsProof.Test262.Destructuring.Controls.unicode_item
#print axioms JsProof.Test262.Destructuring.Controls.gives_name
#print axioms JsProof.Test262.Destructuring.Controls.wrong_name
#print axioms JsProof.Test262.Destructuring.Controls.clash
#print axioms JsProof.Test262.Destructuring.Controls.catch_binding
#print axioms JsProof.Test262.Destructuring.Controls.for_once
#print axioms JsProof.Test262.Destructuring.Controls.for_of
#print axioms JsProof.Test262.Destructuring.Controls.wrong_loop
#print axioms JsProof.Test262.Destructuring.Controls.copy_value
#print axioms JsProof.Test262.Destructuring.Controls.blocked_getter
#print axioms JsProof.Test262.Destructuring.Controls.hidden
#print axioms JsProof.Test262.Destructuring.Controls.wrong_descriptor
