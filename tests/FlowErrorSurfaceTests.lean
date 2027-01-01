import FlowSpecs
import Test262Reflexivity

/-! Generic toString, branding and conservative handling of implementation-specific diagnostics. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ErrorSurfaceTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem display_both :
    observe "function go(){return Error.prototype.toString.call({name:'A',message:'b'})==='A: b'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_default :
    observe "function go(){return Error.prototype.toString.call({})==='Error'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_empty :
    observe "function go(){return Error.prototype.toString.call({name:'',message:'m'})==='m'&&Error.prototype.toString.call({name:'A',message:''})==='A'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_values :
    observe "function go(){return Error.prototype.toString.call({name:2n,message:true})==='2: true'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_order :
    observe "function go(){let n=0;const o={get name(){n++;this.x=8;return 'A'},get message(){n++;return this.x}};return Error.prototype.toString.call(o)==='A: 8'&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_bad_name :
    observe "function go(){let n=0;const o={get name(){throw 3},get message(){n++;return 'X'}};try{Error.prototype.toString.call(o)}catch(e){return n===0&&e===3}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_symbol_name :
    observe "function go(){let n=0;const o={name:Symbol.hasInstance,get message(){n++;return 'X'}};try{Error.prototype.toString.call(o)}catch(e){return e instanceof TypeError&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_bad_message :
    observe "function go(){let n=0;const o={get name(){n++;return 'A'},get message(){throw 4}};try{Error.prototype.toString.call(o)}catch(e){return n===1&&e===4}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_proxy_order :
    observe "function go(){let n='';const p=new Proxy({},{get(t,k){n+=k;return k}});return Error.prototype.toString.call(p)==='name: message'&&n==='namemessage'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem display_primitives :
    observe "function go(){return Error.prototype.toString.call('x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem display_symbol :
    observe "function go(){return Error.prototype.toString.call({message:Symbol.hasInstance})}" =
      .done (.error .typeError) := by kernel_rfl

theorem display_host_name :
    observe "function go(){try{null.x}catch(e){return e.toString()}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem display_object_conversion :
    observe "function go(){return Error({toString(){return 'bad'}}).message==='bad'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem read_stack :
    observe "function go(){const e=TypeError('x');return e.stack}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem identity_proxy :
    observe "function go(){const e=new Error('x');const p=Proxy.revocable(e,{});p.revoke();return Error.isError(e)&&!Error.isError(p.proxy)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem masked_shadow :
    observe "function go(){try{null.x}catch(e){const o={__proto__:e,message:'own'};return o.message==='own'&&Object.hasOwn(o,'message')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem masked_user_throw :
    observe "function go(){try{throw {message:'x'}}catch(e){return e.message==='x'&&!Error.isError(e)}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem host_read :
    observe "function go(){try{null.x}catch(e){return e.message}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_has :
    observe "function go(){try{null.x}catch(e){return 'message' in e}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_own :
    observe "function go(){try{null.x}catch(e){return Object.hasOwn(e,'message')}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_read_child :
    observe "function go(){try{null.x}catch(e){return Object.create(e).message}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_read_proxy :
    observe "function go(){try{null.x}catch(e){return new Proxy(e,{}).message}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_write :
    observe "function go(){try{null.x}catch(e){e.message=1;return true}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_set :
    observe "function go(){try{null.x}catch(e){return Reflect.set(e,'message',1)}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_reflect :
    observe "function go(){try{null.x}catch(e){return Reflect.get(e,'message')}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_delete :
    observe "function go(){try{null.x}catch(e){return delete e.message}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_reflect_delete :
    observe "function go(){try{null.x}catch(e){return Reflect.deleteProperty(e,'message')}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_define :
    observe "function go(){try{null.x}catch(e){return Reflect.defineProperty(e,'message',{value:1})}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_define_own :
    observe "function go(){try{null.x}catch(e){return Object.defineProperty(e,'message',{value:1})}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_check :
    observe "function go(){try{null.x}catch(e){return Object.getOwnPropertyDescriptor(e,'message')}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_check_proxy :
    observe "function go(){try{null.x}catch(e){return Reflect.getOwnPropertyDescriptor(new Proxy(e,{}),'message')}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_stack :
    observe "function go(){try{null.x}catch(e){return e.stack}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_storage :
    observe "function go(){try{null.x}catch(e){return Reflect.set({},'message',true,e)}}" =
      .blocked "error diagnostic" := by kernel_rfl

theorem host_enumerate0 :
    observe "function go(){try{null.x}catch(e){return Reflect.ownKeys(e)}}" =
      .blocked "error diagnostic keys" := by kernel_rfl

theorem host_enumerate1 :
    observe "function go(){try{null.x}catch(e){return Object.getOwnPropertyDescriptors(e)}}" =
      .blocked "error diagnostic keys" := by kernel_rfl

theorem host_enumerate2 :
    observe "function go(){try{null.x}catch(e){return Object.assign({},e)}}" =
      .blocked "error diagnostic keys" := by kernel_rfl

end JsProof.Flow.ErrorSurfaceTests

#print axioms JsProof.Flow.ErrorSurfaceTests.display_both
#print axioms JsProof.Flow.ErrorSurfaceTests.display_default
#print axioms JsProof.Flow.ErrorSurfaceTests.display_empty
#print axioms JsProof.Flow.ErrorSurfaceTests.display_values
#print axioms JsProof.Flow.ErrorSurfaceTests.display_order
#print axioms JsProof.Flow.ErrorSurfaceTests.display_bad_name
#print axioms JsProof.Flow.ErrorSurfaceTests.display_symbol_name
#print axioms JsProof.Flow.ErrorSurfaceTests.display_bad_message
#print axioms JsProof.Flow.ErrorSurfaceTests.display_proxy_order
#print axioms JsProof.Flow.ErrorSurfaceTests.display_primitives
#print axioms JsProof.Flow.ErrorSurfaceTests.display_symbol
#print axioms JsProof.Flow.ErrorSurfaceTests.display_host_name
#print axioms JsProof.Flow.ErrorSurfaceTests.display_object_conversion
#print axioms JsProof.Flow.ErrorSurfaceTests.read_stack
#print axioms JsProof.Flow.ErrorSurfaceTests.identity_proxy
#print axioms JsProof.Flow.ErrorSurfaceTests.masked_shadow
#print axioms JsProof.Flow.ErrorSurfaceTests.masked_user_throw
#print axioms JsProof.Flow.ErrorSurfaceTests.host_read
#print axioms JsProof.Flow.ErrorSurfaceTests.host_has
#print axioms JsProof.Flow.ErrorSurfaceTests.host_own
#print axioms JsProof.Flow.ErrorSurfaceTests.host_read_child
#print axioms JsProof.Flow.ErrorSurfaceTests.host_read_proxy
#print axioms JsProof.Flow.ErrorSurfaceTests.host_write
#print axioms JsProof.Flow.ErrorSurfaceTests.host_set
#print axioms JsProof.Flow.ErrorSurfaceTests.host_reflect
#print axioms JsProof.Flow.ErrorSurfaceTests.host_delete
#print axioms JsProof.Flow.ErrorSurfaceTests.host_reflect_delete
#print axioms JsProof.Flow.ErrorSurfaceTests.host_define
#print axioms JsProof.Flow.ErrorSurfaceTests.host_define_own
#print axioms JsProof.Flow.ErrorSurfaceTests.host_check
#print axioms JsProof.Flow.ErrorSurfaceTests.host_check_proxy
#print axioms JsProof.Flow.ErrorSurfaceTests.host_stack
#print axioms JsProof.Flow.ErrorSurfaceTests.host_storage
#print axioms JsProof.Flow.ErrorSurfaceTests.host_enumerate0
#print axioms JsProof.Flow.ErrorSurfaceTests.host_enumerate1
#print axioms JsProof.Flow.ErrorSurfaceTests.host_enumerate2
