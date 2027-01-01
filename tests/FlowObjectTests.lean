import FlowSpecs
import Test262Reflexivity

/-! Closed source-to-execution controls. In particular a missing derivation,
an incomplete search and an abrupt JavaScript completion are distinct. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 96 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem alias :
    observe "function go(){let b={x:2n};return Object.assign(b,b)===b && b.x===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem partial_write :
    observe "function go(){let b={x:0n};Object.preventExtensions(b);try{Object.assign(b,{x:3n,y:4n})}catch{return b.x===3n && !Object.hasOwn(b,'y')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_order :
    observe "function go(){let b={};b[5]=7n;Object.preventExtensions(b);let a={};a[5]=8n;a[3]=2n;try{Object.assign(b,a)}catch{return b[5]===7n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem skip_sources :
    observe "function go(){let b=Object.assign({},null,undefined,{a:2n},{a:3n});return b.a===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem string :
    observe "function go(){let b=Object.assign({},'ab');return b[0]==='a' && b[1]==='b' && !Object.hasOwn(b,'length')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_proto :
    observe "function go(){let o=Object.create(null);o.__proto__=7n;return Object.getPrototypeOf(o)===null && Object.hasOwn(o,'__proto__') && o.__proto__===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy :
    observe "function go(){let a=Object.create(null);a.__proto__={x:7n};let b=Object.assign({},a);return !Object.hasOwn(b,'__proto__') && b.x===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cycle :
    observe "function go(){let a={};let b=Object.create(a);try{Object.setPrototypeOf(a,b)}catch{return Object.getPrototypeOf(b)===a && Object.getPrototypeOf(a)!==b}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed :
    observe "function go(){let a={};let b=Object.create(a);Object.preventExtensions(b);return !Object.isExtensible(b) && Object.setPrototypeOf(b,a)===b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem same_value :
    observe "function go(){return Object.is(0/0,0/0) && !Object.is(-0,0) && Object.is(2n,2n)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem absent :
    observe "function go(){return !Object.hasOwn(Object.create({p:5n}),'p') && Object.hasOwn('hi',1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow :
    observe "function call(a,b){return this.x+a+b} function go(){let Object={x:1n,assign:call};return Object.assign(2n,4n)===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem strict :
    observe "function go(){return Object.assign(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem blocked :
    observe "function go(){return Object.assign(false,{x:1n})}" =
      .blocked "assignment wrapper" := by kernel_rfl

theorem descriptors :
    observe "function go(){let o=Object.create(null,{x:{value:1n}});return o.x===1n && Object.getPrototypeOf(o)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ObjectTests

#print axioms JsProof.Flow.ObjectTests.alias
#print axioms JsProof.Flow.ObjectTests.partial_write
#print axioms JsProof.Flow.ObjectTests.key_order
#print axioms JsProof.Flow.ObjectTests.skip_sources
#print axioms JsProof.Flow.ObjectTests.string
#print axioms JsProof.Flow.ObjectTests.null_proto
#print axioms JsProof.Flow.ObjectTests.legacy
#print axioms JsProof.Flow.ObjectTests.cycle
#print axioms JsProof.Flow.ObjectTests.closed
#print axioms JsProof.Flow.ObjectTests.same_value
#print axioms JsProof.Flow.ObjectTests.absent
#print axioms JsProof.Flow.ObjectTests.shadow
#print axioms JsProof.Flow.ObjectTests.strict
#print axioms JsProof.Flow.ObjectTests.blocked
#print axioms JsProof.Flow.ObjectTests.descriptors
