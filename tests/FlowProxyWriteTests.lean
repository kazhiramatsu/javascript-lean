import FlowSpecs
import Test262Reflexivity

/-! Forwarded writes, descriptor conversion, deletion and partial effects. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyWriteTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2100 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem strict_visible :
    observe "function go(){const t={x:1};const p=new Proxy(t,{set(t,k,v,r){t[k]=v+1;return false}});try{p.x=4}catch{return t.x===5}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem write_pass :
    observe "function go(){const t={};const p=new Proxy(t,{});const y=p.x=2;return y===2&&t.x===2&&p.x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem identity_args :
    observe "function go(){const t={};const h={set(base,k,v,r){return r===p&&t===base&&v===7&&k==='x'&&this===h}};const p=new Proxy(t,h);return (p.x=7)===7&&t.x===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem strict_refused :
    observe "function go(){const t={x:1};const p=new Proxy(t,{set(){return 0}});p.x=3}" =
      .done (.error .typeError) := by kernel_rfl

theorem soft_refused :
    observe "function go(){const t={x:1};const p=new Proxy(t,{set(){return false}});return !Reflect.set(p,'x',3)&&t.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_set :
    observe "function go(){const t={};const p=new Proxy(t,{set(t,k,v){t[k]=v;throw v}});try{Reflect.set(p,'x',9)}catch(e){return e===9&&t.x===9}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem never_get :
    observe "function go(){const p=new Proxy({set x(v){this.y=v},get x(){throw 0}},{});p.x=3;return p.y===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherit_set :
    observe "function go(){const t={__proto__:{set x(v){this.y=v}}};const a={};const p=new Proxy(t,{});return Reflect.set(p,'x',5,a)&&a.y===5&&!('y'in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_not_target :
    observe "function go(){const t={x:0};const a={};return Reflect.set(new Proxy(t,{}),'x',4,a)&&a.x===4&&t.x===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_receiver :
    observe "function go(){const t={x:0};return !Reflect.set(t,'x',4,undefined)&&t.x===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem accessor_receiver :
    observe "function go(){const a={set x(v){throw 0}};const t={x:0};return !Reflect.set(t,'x',5,a)&&t.x===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nonobject_setter :
    observe "function go(){let out=0;const t={set x(v){out=this+v}};return Reflect.set(t,'x',5,3)&&out===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem soft_locked :
    observe "function go(){const t=Object.defineProperty({},'x',{value:1});return !Reflect.set(new Proxy(t,{}),'x',2)&&t.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_receiver :
    observe "function go(){let seen=0;const a=new Proxy({},{getOwnPropertyDescriptor(t,k){seen=seen*10+1},defineProperty(t,k,d){seen=seen*10+2;return d.value===4&&d.writable&&d.configurable&&d.enumerable}});return Reflect.set({x:1},'x',4,a)&&seen===12}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem partial_receiver :
    observe "function go(){const t={x:1};let right=false;const p=new Proxy(t,{defineProperty(t,k,d){right=!('writable'in d)&&!('configurable'in d)&&!('enumerable'in d);return Reflect.defineProperty(t,k,d)}});p.x=4;return right&&t.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem after_locked :
    observe "function go(){const t={};const p=new Proxy(t,{set(t,k){Object.defineProperty(t,k,{value:1});return true}});return Reflect.set(p,'x',2)}" =
      .done (.error .typeError) := by kernel_rfl

theorem same_locked :
    observe "function go(){const t=Object.defineProperty({},'x',{value:1});const p=new Proxy(t,{set(){return 1}});return Reflect.set(p,'x',1)&&(p.x=1)===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_setter :
    observe "function go(){const t=Object.defineProperty({},'x',{set:undefined});const p=new Proxy(t,{set(){return true}});p.x=0}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_virtual :
    observe "function go(){const t=Object.preventExtensions({});const p=new Proxy(t,{set(){return true}});return Reflect.set(p,'x',1)&&!Object.hasOwn(t,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem refused_early :
    observe "function go(){const r=Proxy.revocable({},{});const p=new Proxy(r.proxy,{set(){r.revoke();return false}});return !Reflect.set(p,'x',1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem checked_after :
    observe "function go(){const r=Proxy.revocable({},{});const p=new Proxy(r.proxy,{set(){r.revoke();return true}});p.x=0}" =
      .done (.error .typeError) := by kernel_rfl

theorem array_write :
    observe "function go(){const a=new Proxy([2,4],{});a[4]=42;return a.length===5&&a[4]===42&&Array.isArray(a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_shorten :
    observe "function go(){const a=[1,2,3,4];Object.defineProperty(a,'1',{configurable:false});const p=new Proxy(a,{});return !Reflect.set(p,'length',0)&&a.length===2&&!(3 in p)&&p[1]===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_range :
    observe "function go(){return Reflect.set(new Proxy([],{}),'length',-1)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem delete_forward :
    observe "function go(){const t={x:2};const p=new Proxy(t,{});return delete p.x&&!('x'in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_absent :
    observe "function go(){const p=new Proxy({},{deleteProperty(t,k){return k==='x'}});return Reflect.deleteProperty(p,'x')&&!Reflect.deleteProperty(p,'y')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_strict :
    observe "function go(){const p=new Proxy({x:1},{deleteProperty(){return false}});delete p.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem delete_virtual :
    observe "function go(){const t={x:1};const p=new Proxy(t,{deleteProperty(){return 1}});return delete p.x&&t.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_permanent :
    observe "function go(){const t=Object.defineProperty({},'x',{value:3});return Reflect.deleteProperty(new Proxy(t,{deleteProperty(){return 1}}),'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem delete_closed :
    observe "function go(){const t=Object.preventExtensions({x:2});const p=new Proxy(t,{deleteProperty(){return true}});delete p.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem delete_post :
    observe "function go(){const t=Object.preventExtensions({x:2});const p=new Proxy(t,{deleteProperty(t,k){return delete t[k]}});return delete p.x&&!('x'in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_soft :
    observe "function go(){const t=Object.defineProperty({},'a',{value:1});return !Reflect.deleteProperty(t,'a')&&'a'in t}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_revoked :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();delete r.proxy.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_false :
    observe "function go(){const p=new Proxy({},{defineProperty(){return false}});return !Reflect.defineProperty(p,'a',{})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_throw :
    observe "function go(){const p=new Proxy({},{defineProperty(){return false}});Object.defineProperty(p,'a',{})}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_pass :
    observe "function go(){const t={};const p=new Proxy(t,{defineProperty(t,k,d){return Reflect.defineProperty(t,k,d)}});return Object.defineProperty(p,'a',{value:1})===p&&t.a===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_partial :
    observe "function go(){const p=new Proxy({},{defineProperty(t,k,d){return !('writable'in d)&&d.value===8&&Object.hasOwn(d,'value')}});return Reflect.defineProperty(p,'x',{value:8})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_descriptor_order :
    observe "function go(){let ok=false;const p=new Proxy({},{defineProperty(t,k,d){const v=Reflect.ownKeys(d);ok=v[0]==='value'&&v[1]==='writable'&&v[2]==='enumerable'&&v[3]==='configurable';return true}});Reflect.defineProperty(p,'x',{configurable:true,writable:false,value:3,enumerable:true});return ok}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_permanent :
    observe "function go(){const p=new Proxy({},{defineProperty(){return true}});return Reflect.defineProperty(p,'a',{configurable:false})}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_mismatch :
    observe "function go(){const t=Object.defineProperty({},'a',{value:1});return Reflect.defineProperty(new Proxy(t,{defineProperty(){return true}}),'a',{value:2})}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_closed :
    observe "function go(){const t=Object.preventExtensions({});return Reflect.defineProperty(new Proxy(t,{defineProperty(){return true}}),'a',{})}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_writable :
    observe "function go(){const t=Object.defineProperty({},'a',{writable:true});const p=new Proxy(t,{defineProperty(){return 1}});return Reflect.defineProperty(p,'a',{writable:false})}" =
      .done (.error .typeError) := by kernel_rfl

theorem def_close_after :
    observe "function go(){const t=Object.defineProperty({},'a',{writable:true});const p=new Proxy(t,{defineProperty(t,k,d){return Reflect.defineProperty(t,k,d)}});return Reflect.defineProperty(p,'a',{writable:false})&&!Object.getOwnPropertyDescriptor(t,'a').writable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_first :
    observe "function go(){let n=0;const p=new Proxy({},{get defineProperty(){n++;return ()=>true}});try{Reflect.defineProperty(p,'x',{value:1,get(){}})}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_proxy_input :
    observe "function go(){let s='';const d=new Proxy({value:3},{has(t,k){s=s+k;return k in t},get(t,k){s=s+'!';return t[k]}});const a={};Object.defineProperty(a,'x',d);return a.x===3&&s==='enumerableconfigurablevalue!writablegetset'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_many :
    observe "function go(){const t={};const p=new Proxy(t,{defineProperty(t,k,d){if(k==='b')return false;return Reflect.defineProperty(t,k,d)}});try{Object.defineProperties(p,{a:{value:1},b:{value:2}})}catch{return t.a===1&&t.b===undefined}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem def_conversion_abrupt :
    observe "function go(){let n=0;const p=new Proxy({},{defineProperty(){n++;return true}});try{Object.defineProperties(p,{a:{value:2},get b(){throw 0}})}catch(e){return n===0&&e===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyWriteTests

#print axioms JsProof.Flow.ProxyWriteTests.strict_visible
#print axioms JsProof.Flow.ProxyWriteTests.write_pass
#print axioms JsProof.Flow.ProxyWriteTests.identity_args
#print axioms JsProof.Flow.ProxyWriteTests.strict_refused
#print axioms JsProof.Flow.ProxyWriteTests.soft_refused
#print axioms JsProof.Flow.ProxyWriteTests.throw_set
#print axioms JsProof.Flow.ProxyWriteTests.never_get
#print axioms JsProof.Flow.ProxyWriteTests.inherit_set
#print axioms JsProof.Flow.ProxyWriteTests.receiver_not_target
#print axioms JsProof.Flow.ProxyWriteTests.missing_receiver
#print axioms JsProof.Flow.ProxyWriteTests.accessor_receiver
#print axioms JsProof.Flow.ProxyWriteTests.nonobject_setter
#print axioms JsProof.Flow.ProxyWriteTests.soft_locked
#print axioms JsProof.Flow.ProxyWriteTests.proxy_receiver
#print axioms JsProof.Flow.ProxyWriteTests.partial_receiver
#print axioms JsProof.Flow.ProxyWriteTests.after_locked
#print axioms JsProof.Flow.ProxyWriteTests.same_locked
#print axioms JsProof.Flow.ProxyWriteTests.no_setter
#print axioms JsProof.Flow.ProxyWriteTests.closed_virtual
#print axioms JsProof.Flow.ProxyWriteTests.refused_early
#print axioms JsProof.Flow.ProxyWriteTests.checked_after
#print axioms JsProof.Flow.ProxyWriteTests.array_write
#print axioms JsProof.Flow.ProxyWriteTests.array_shorten
#print axioms JsProof.Flow.ProxyWriteTests.array_range
#print axioms JsProof.Flow.ProxyWriteTests.delete_forward
#print axioms JsProof.Flow.ProxyWriteTests.delete_absent
#print axioms JsProof.Flow.ProxyWriteTests.delete_strict
#print axioms JsProof.Flow.ProxyWriteTests.delete_virtual
#print axioms JsProof.Flow.ProxyWriteTests.delete_permanent
#print axioms JsProof.Flow.ProxyWriteTests.delete_closed
#print axioms JsProof.Flow.ProxyWriteTests.delete_post
#print axioms JsProof.Flow.ProxyWriteTests.delete_soft
#print axioms JsProof.Flow.ProxyWriteTests.delete_revoked
#print axioms JsProof.Flow.ProxyWriteTests.def_false
#print axioms JsProof.Flow.ProxyWriteTests.def_throw
#print axioms JsProof.Flow.ProxyWriteTests.def_pass
#print axioms JsProof.Flow.ProxyWriteTests.def_partial
#print axioms JsProof.Flow.ProxyWriteTests.def_descriptor_order
#print axioms JsProof.Flow.ProxyWriteTests.def_permanent
#print axioms JsProof.Flow.ProxyWriteTests.def_mismatch
#print axioms JsProof.Flow.ProxyWriteTests.def_closed
#print axioms JsProof.Flow.ProxyWriteTests.def_writable
#print axioms JsProof.Flow.ProxyWriteTests.def_close_after
#print axioms JsProof.Flow.ProxyWriteTests.def_first
#print axioms JsProof.Flow.ProxyWriteTests.def_proxy_input
#print axioms JsProof.Flow.ProxyWriteTests.def_many
#print axioms JsProof.Flow.ProxyWriteTests.def_conversion_abrupt
