import FlowSpecs
import Test262Reflexivity

/-! Own-key validation order, descriptor snapshots and assignment. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyKeyTests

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

theorem plain_keys :
    observe "function go(){const a=Reflect.ownKeys({y:4,3:5,x:2,1:9});return a.length===4&&a[0]==='1'&&a[1]==='3'&&a[2]==='y'&&a[3]==='x'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_order :
    observe "function go(){const x={a:1,b:2};const p=new Proxy(x,{ownKeys(){return ['b','a']}});const r=Reflect.ownKeys(p);return r[0]==='b'&&r[1]==='a'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_like :
    observe "function go(){const p=new Proxy({},{ownKeys(){return {length:'2',0:'q',get 1(){return 'b'}}}});const a=Reflect.ownKeys(p);return a.length===2&&a[0]==='q'&&a[1]==='b'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem list_proxy :
    observe "function go(){let s='';const bag=new Proxy(['a'],{get(t,k){s=s+k;return t[k]}});const p=new Proxy({},{ownKeys(){return bag}});return Reflect.ownKeys(p)[0]==='a'&&s==='length0'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_primitives :
    observe "function go(){return Reflect.ownKeys(new Proxy({},{ownKeys(){return 'x'}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem key_hole :
    observe "function go(){return Reflect.ownKeys(new Proxy({},{ownKeys(){return ['a',,'b']}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem key_number :
    observe "function go(){return Reflect.ownKeys(new Proxy({},{ownKeys(){return [2]}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem key_duplicate :
    observe "function go(){return Reflect.ownKeys(new Proxy({},{ownKeys(){return ['q','q']}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem key_type_first :
    observe "function go(){let n=0;const keys={length:2,0:3,get 1(){n++;return 'x'}};const p=new Proxy({},{ownKeys(){return keys}});try{Reflect.ownKeys(p)}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem duplicate_late :
    observe "function go(){const keys={length:3,0:'a',1:'a',get 2(){throw 7}};try{Reflect.ownKeys(new Proxy({},{ownKeys(){return keys}}))}catch(v){return v===7}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem non_configurable :
    observe "function go(){const t=Object.defineProperty({},'x',{value:3});return Reflect.ownKeys(new Proxy(t,{ownKeys(){return []}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_extra :
    observe "function go(){const t=Object.preventExtensions({a:2});return Reflect.ownKeys(new Proxy(t,{ownKeys(){return ['a','b']}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_missing :
    observe "function go(){const t=Object.preventExtensions({a:2});return Reflect.ownKeys(new Proxy(t,{ownKeys(){return []}}))}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_reorder :
    observe "function go(){const t=Object.preventExtensions({a:2,b:3});const a=Reflect.ownKeys(new Proxy(t,{ownKeys(){return ['b','a']}}));return a[0]==='b'&&a[1]==='a'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem post_list :
    observe "function go(){const t={x:1};const p=new Proxy(t,{ownKeys(){return {get length(){delete t.x;Object.preventExtensions(t);return 0}}}});return Reflect.ownKeys(p).length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_order :
    observe "function go(){let s='';const inner=new Proxy({a:0},{isExtensible(){s=s+'e';return true},ownKeys(){s=s+'k';return ['a']},getOwnPropertyDescriptor(t,k){s=s+'d';return Reflect.getOwnPropertyDescriptor(t,k)}});const p=new Proxy(inner,{ownKeys(){s=s+'o';return []}});Reflect.ownKeys(p);return s==='oekd'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem all_descriptors :
    observe "function go(){const t=Object.defineProperty({y:1},'1',{value:1});const a=new Proxy(t,{getOwnPropertyDescriptor(t,k){if(k==='y')throw 8;return Reflect.getOwnPropertyDescriptor(t,k)}});const p=new Proxy(a,{ownKeys(){return []}});try{Reflect.ownKeys(p)}catch(e){return e===8}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem virtual_descriptor :
    observe "function go(){const p=new Proxy({},{getOwnPropertyDescriptor(t,k){return {value:3,configurable:true}}});const d=Reflect.getOwnPropertyDescriptor(p,'x');return Object.hasOwn(p,'x')&&!d.writable&&!d.enumerable&&d.configurable&&d.value===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_descriptor :
    observe "function go(){const p=new Proxy({},{getOwnPropertyDescriptor(){return false}});return Object.hasOwn(p,'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem must_configure :
    observe "function go(){const p=new Proxy({},{getOwnPropertyDescriptor(){return {value:2}}});return Object.getOwnPropertyDescriptor(p,'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem own_locked :
    observe "function go(){const t=Object.defineProperty({},'a',{value:2});const p=new Proxy(t,{getOwnPropertyDescriptor(){}});return Object.hasOwn(p,'a')}" =
      .done (.error .typeError) := by kernel_rfl

theorem own_closed :
    observe "function go(){const t=Object.preventExtensions({a:2});const p=new Proxy(t,{getOwnPropertyDescriptor(){}});return Object.hasOwn(p,'a')}" =
      .done (.error .typeError) := by kernel_rfl

theorem own_after :
    observe "function go(){const t=Object.preventExtensions({a:2});const p=new Proxy(t,{getOwnPropertyDescriptor(t,k){delete t[k]}});return !Object.hasOwn(p,'a')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem conversion_snapshot :
    observe "function go(){const t={};const p=new Proxy(t,{getOwnPropertyDescriptor(){return {get configurable(){Object.preventExtensions(t);return true},value:4}}});return Reflect.getOwnPropertyDescriptor(p,'x').value===4&&!Object.isExtensible(t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem descriptor_before :
    observe "function go(){const t={};const p=new Proxy(t,{getOwnPropertyDescriptor(){return {get configurable(){Object.defineProperty(t,'x',{value:4});return false},value:4}}});return Object.hasOwn(p,'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem getter_descriptor :
    observe "function go(){const f=()=>3;const t=Object.defineProperty({},'x',{get:f});const p=new Proxy(t,{getOwnPropertyDescriptor(){return {get:f}}});return Object.getOwnPropertyDescriptor(p,'x').get===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem own_all :
    observe "function go(){const p=new Proxy({x:1},{getOwnPropertyDescriptor(t,k){return {value:4,configurable:true,enumerable:true}}});return Object.getOwnPropertyDescriptors(p).x.value===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem own_all_mutate :
    observe "function go(){const t={a:1,b:2};const p=new Proxy(t,{getOwnPropertyDescriptor(t,k){if(k==='a')delete t.b;return Reflect.getOwnPropertyDescriptor(t,k)}});const all=Object.getOwnPropertyDescriptors(p);return all.a.value===1&&!('b'in all)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_read :
    observe "function go(){const p=new Proxy({a:5,b:6},{ownKeys(){return ['b','a']},get(t,k){return t[k]+1}});const y=Object.assign({},p);return y.a===6&&y.b===7&&Reflect.ownKeys(y)[0]==='b'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_order :
    observe "function go(){let s='';const p=new Proxy({a:1,b:2},{ownKeys(t){s=s+'k';return Reflect.ownKeys(t)},getOwnPropertyDescriptor(t,k){s=s+'d'+k;return Reflect.getOwnPropertyDescriptor(t,k)},get(t,k){s=s+'g'+k;return t[k]}});const q=new Proxy({},{set(t,k,v){s=s+'s'+k;return true}});return Object.assign(q,p)===q&&s==='kdagasadbgbsb'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_abrupt :
    observe "function go(){const t={};const p=new Proxy(t,{set(t,k,v){if(k==='b')return false;t[k]=v;return true}});try{Object.assign(p,{a:1,b:2,c:3})}catch{return t.a===1&&!('b'in t)&&!('c'in t)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_snapshot :
    observe "function go(){const t={a:1,b:2};const p=new Proxy(t,{get(t,k){t.c=4;delete t.b;return t[k]}});const v=Object.assign({},p);return v.a===1&&!('b'in v)&&!('c'in v)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_virtual :
    observe "function go(){const p=new Proxy({},{ownKeys(){return ['v','q']},getOwnPropertyDescriptor(t,k){return {enumerable:k==='v',configurable:true}},get(t,k){if(k==='q')throw 5;return 9}});const v=Object.assign({},p);return v.v===9&&!('q'in v)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lookup_revoked :
    observe "function go(){let r;r=Proxy.revocable({x:3},{ownKeys(){r.revoke();return ['x']}});const v=Reflect.ownKeys(r.proxy)[0];try{Object.assign({},r.proxy)}catch{return v==='x'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyKeyTests

#print axioms JsProof.Flow.ProxyKeyTests.plain_keys
#print axioms JsProof.Flow.ProxyKeyTests.key_order
#print axioms JsProof.Flow.ProxyKeyTests.array_like
#print axioms JsProof.Flow.ProxyKeyTests.list_proxy
#print axioms JsProof.Flow.ProxyKeyTests.key_primitives
#print axioms JsProof.Flow.ProxyKeyTests.key_hole
#print axioms JsProof.Flow.ProxyKeyTests.key_number
#print axioms JsProof.Flow.ProxyKeyTests.key_duplicate
#print axioms JsProof.Flow.ProxyKeyTests.key_type_first
#print axioms JsProof.Flow.ProxyKeyTests.duplicate_late
#print axioms JsProof.Flow.ProxyKeyTests.non_configurable
#print axioms JsProof.Flow.ProxyKeyTests.closed_extra
#print axioms JsProof.Flow.ProxyKeyTests.closed_missing
#print axioms JsProof.Flow.ProxyKeyTests.closed_reorder
#print axioms JsProof.Flow.ProxyKeyTests.post_list
#print axioms JsProof.Flow.ProxyKeyTests.nested_order
#print axioms JsProof.Flow.ProxyKeyTests.all_descriptors
#print axioms JsProof.Flow.ProxyKeyTests.virtual_descriptor
#print axioms JsProof.Flow.ProxyKeyTests.bad_descriptor
#print axioms JsProof.Flow.ProxyKeyTests.must_configure
#print axioms JsProof.Flow.ProxyKeyTests.own_locked
#print axioms JsProof.Flow.ProxyKeyTests.own_closed
#print axioms JsProof.Flow.ProxyKeyTests.own_after
#print axioms JsProof.Flow.ProxyKeyTests.conversion_snapshot
#print axioms JsProof.Flow.ProxyKeyTests.descriptor_before
#print axioms JsProof.Flow.ProxyKeyTests.getter_descriptor
#print axioms JsProof.Flow.ProxyKeyTests.own_all
#print axioms JsProof.Flow.ProxyKeyTests.own_all_mutate
#print axioms JsProof.Flow.ProxyKeyTests.assign_read
#print axioms JsProof.Flow.ProxyKeyTests.assign_order
#print axioms JsProof.Flow.ProxyKeyTests.assign_abrupt
#print axioms JsProof.Flow.ProxyKeyTests.assign_snapshot
#print axioms JsProof.Flow.ProxyKeyTests.assign_virtual
#print axioms JsProof.Flow.ProxyKeyTests.lookup_revoked
