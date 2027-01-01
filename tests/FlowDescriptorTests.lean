import FlowSpecs
import Test262Reflexivity

/-! Closed source-to-execution controls. In particular a missing derivation,
an incomplete search and an abrupt JavaScript completion are distinct. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DescriptorTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

-- A descriptor round trip contains two full conversion passes and
-- nested getters. Leave room for the state reads at each field.
private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 192 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem getter :
    observe "function read(){this.n++;return this.n} function go(){let a={n:0n};Object.defineProperty(a,'x',{get:read,enumerable:true});let b=Object.assign({},a);return b.x===1n && a.n===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter :
    observe "function write(v){this.n=v;throw v} function go(){let a=Object.create(null,{x:{set:write}});let b=Object.create(a);try{Object.assign(b,{x:4n})}catch(e){return e===4n && b.n===4n && !Object.hasOwn(b,'x')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_fields :
    observe "function go(){let proto={value:8n,writable:true};let a=Object.create(null,{x:Object.create(proto)});a.x++;return a.x===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mutation :
    observe "function read(){Object.defineProperty(this,'y',{enumerable:false});return 3n} function go(){let s=Object.create(null,{x:{enumerable:true,get:read},y:{configurable:true,value:7n,enumerable:true}});let t=Object.assign({},s);return t.x===3n && !Object.hasOwn(t,'y')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem update_target :
    observe "function read(){Object.preventExtensions(this.dst);return 2n} function go(){let d={dst:{}};Object.defineProperty(d,'value',{get:read});try{Object.defineProperty(d.dst,'x',d)}catch{return !Object.isExtensible(d.dst) && !Object.hasOwn(d.dst,'x')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_order :
    observe "function read(){this.writable=true;return 2n} function go(){let d={};Object.defineProperty(d,'value',{get:read});let o=Object.create(null,{x:d});o.x++;return o.x===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem conversion_throws :
    observe "function read(){this.n=7n;throw this} function go(){let d={};Object.defineProperty(d,'enumerable',{get:read});let o={};try{Object.defineProperties(o,{x:{value:4n},y:d})}catch(e){return e===d && d.n===7n && !Object.hasOwn(o,'x')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem commit_throws :
    observe "function go(){let o=Object.create(null,{y:{value:1n}});try{Object.defineProperties(o,{x:{value:3n},y:{value:4n}})}catch{return o.x===3n && o.y===1n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_get :
    observe "function read(){throw this} function go(){let a=Object.create(null,{x:{get:read}});let d=Object.getOwnPropertyDescriptor(a,'x');return d.get===read && d.set===undefined && !d.configurable && !d.enumerable && !Object.hasOwn(d,'value')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem round_trip :
    observe "function read(){return this.n} function go(){let a=Object.create(null,{x:{get:read},n:{value:3n,writable:true}});let b=Object.create(null,Object.getOwnPropertyDescriptors(a));b.n=2n;return b.x===2n && a.x===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem same_nan :
    observe "function go(){let a=Object.create(null,{x:{value:0/0}});return Object.defineProperty(a,'x',{value:0/0})===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem opposite_zero :
    observe "function go(){let a=Object.create(null,{x:{value:-0}});try{Object.defineProperty(a,'x',{value:0})}catch{return Object.is(a.x,-0)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_get :
    observe "function go(){return Object.defineProperty({},'x',{get:null})}" =
      .done (.error .typeError) := by kernel_rfl

theorem mixed :
    observe "function go(){return Object.defineProperty({},'x',{get:undefined,writable:false})}" =
      .done (.error .typeError) := by kernel_rfl

theorem attr_string :
    observe "function go(){let d=Object.getOwnPropertyDescriptor('hi',0);return d.value==='h' && !d.writable && d.enumerable && !d.configurable}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.DescriptorTests

#print axioms JsProof.Flow.DescriptorTests.getter
#print axioms JsProof.Flow.DescriptorTests.setter
#print axioms JsProof.Flow.DescriptorTests.inherited_fields
#print axioms JsProof.Flow.DescriptorTests.mutation
#print axioms JsProof.Flow.DescriptorTests.update_target
#print axioms JsProof.Flow.DescriptorTests.field_order
#print axioms JsProof.Flow.DescriptorTests.conversion_throws
#print axioms JsProof.Flow.DescriptorTests.commit_throws
#print axioms JsProof.Flow.DescriptorTests.no_get
#print axioms JsProof.Flow.DescriptorTests.round_trip
#print axioms JsProof.Flow.DescriptorTests.same_nan
#print axioms JsProof.Flow.DescriptorTests.opposite_zero
#print axioms JsProof.Flow.DescriptorTests.bad_get
#print axioms JsProof.Flow.DescriptorTests.mixed
#print axioms JsProof.Flow.DescriptorTests.attr_string
