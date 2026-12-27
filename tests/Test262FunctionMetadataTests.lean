import Test262FunctionMetadataFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.FunctionMetadata.Program.check
#print axioms JsProof.Test262.FunctionMetadata.Program.run
#print axioms JsProof.Test262.FunctionMetadata.Program.Success
#print axioms JsProof.Test262.FunctionMetadata.Pass
#print axioms JsProof.Test262.FunctionMetadata.parse
#print axioms JsProof.Test262.FunctionMetadata.lexAll
#print axioms JsProof.Test262.FunctionMetadata.Inspected
#print axioms JsProof.Test262.FunctionMetadata.Transition
#print axioms JsProof.Test262.FunctionMetadata.Runs
#print axioms JsProof.Test262.FunctionMetadata.installedAll
#print axioms JsProof.Test262.FunctionMetadata.FunctionValue.title
#print axioms JsProof.Test262.FunctionMetadata.Creation.eval
#print axioms JsProof.Test262.FunctionMetadata.Read.request
#print axioms JsProof.Test262.FunctionMetadata.Expression.eval
#print axioms JsProof.Test262.FunctionMetadata.Read.declare
#print axioms JsProof.Test262.FunctionMetadata.inspect
#print axioms JsProof.Test262.FunctionMetadata.splitBind
#print axioms JsProof.Test262.FunctionMetadata.parsed
#print axioms JsProof.Test262.FunctionMetadata.slots_length
#print axioms JsProof.Test262.FunctionMetadata.slots_name
#print axioms JsProof.Test262.FunctionMetadata.allocation
#print axioms JsProof.Test262.FunctionMetadata.described
#print axioms JsProof.Test262.FunctionMetadata.installed
#print axioms JsProof.Test262.FunctionMetadata.own_read
#print axioms JsProof.Test262.FunctionMetadata.property_written
#print axioms JsProof.Test262.FunctionMetadata.readonly_probe
#print axioms JsProof.Test262.FunctionMetadata.inspected
#print axioms JsProof.Test262.FunctionMetadata.Inspected.deleted
#print axioms JsProof.Test262.FunctionMetadata.transition
#print axioms JsProof.Test262.FunctionMetadata.runs
#print axioms JsProof.Test262.FunctionMetadata.Transition.observations
#print axioms JsProof.Test262.FunctionMetadata.Runs.observations
#print axioms JsProof.Test262.FunctionMetadata.Program.success
#print axioms JsProof.Test262.FunctionMetadata.pass
#print axioms JsProof.Test262.FunctionMetadata.explicit_wins
#print axioms JsProof.Test262.FunctionMetadata.contextual
#print axioms JsProof.Test262.FunctionMetadata.comma_suppresses
#print axioms JsProof.Test262.FunctionMetadata.targets
#print axioms JsProof.Test262.FunctionMetadata.symbol_titles
#print axioms JsProof.Test262.FunctionMetadata.absent_vs_empty
#print axioms JsProof.Test262.FunctionMetadata.new_symbol
#print axioms JsProof.Test262.FunctionMetadata.length_prefix
#print axioms JsProof.Test262.FunctionMetadata.length_plain
#print axioms JsProof.Test262.FunctionMetadata.Inspected.initial
#print axioms JsProof.Test262.FunctionMetadata.Inspected.no_repeat
#print axioms JsProof.Test262.FunctionMetadata.repeat_missing

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var first,second;first=(function(){});(second)=function(){};verifyProperty(first,'name',{value:\"first\",writable:false,enumerable:false,configurable:true});verifyProperty(second,'name',{value:\"\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const count=(x,y=4,z,)=>{};verifyProperty(count,'length',{value:1,writable:false,enumerable:false,configurable:true});verifyProperty(count,'name',{value:\"count\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "function* produce(a,b){}verifyProperty(produce,'name',{value:\"produce\",writable:false,enumerable:false,configurable:true});verifyProperty(produce,'length',{value:2,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "let f=class Explicit {constructor(a,b=4,c){}};verifyProperty(f,'name',{value:\"Explicit\",writable:false,enumerable:false,configurable:true});verifyProperty(f,'length',{value:1,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const fn=(0,function named(){});verifyProperty(fn,'name',{value:\"named\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var unlikelyValue=()=>{};verifyProperty(unlikelyValue,'name',{value:\"unlikelyValue\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var keyA=Symbol();var keyB=Symbol('');const obj={get [keyA](){},set [keyB](v=1){}};verifyProperty(Object.getOwnPropertyDescriptor(obj,keyA).get,'name',{value:\"get \",writable:false,enumerable:false,configurable:true});verifyProperty(Object.getOwnPropertyDescriptor(obj,keyB).set,'name',{value:\"set []\",writable:false,enumerable:false,configurable:true});verifyProperty(Object.getOwnPropertyDescriptor(obj,keyB).set,'length',{value:0,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const a=Symbol('q'); const b=Symbol('q');const obj={[a](x){},*[b](x,y){}};verifyProperty(obj[a],'name',{value:\"[q]\",writable:false,enumerable:false,configurable:true});verifyProperty(obj[b],'name',{value:\"[q]\",writable:false,enumerable:false,configurable:true});verifyProperty(obj[a],'length',{value:1,writable:false,enumerable:false,configurable:true});verifyProperty(obj[b],'length',{value:2,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var k=Symbol('\\uD800');class Setters { static set [k](val){} }verifyProperty(Object.getOwnPropertyDescriptor(Setters,k).set,'name',{value:\"set [\\ud800]\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const obj={*work(){}};var ref=obj.work;verifyProperty(obj,'work',{writable:true,enumerable:true,configurable:true});verifyProperty(ref,'name',{value:\"work\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var obj={a:class {},b:(0,function(){}),c:class Declared {}};verifyProperty(obj.a,'name',{value:\"a\",writable:false,enumerable:false,configurable:true});verifyProperty(obj.b,'name',{value:\"\",writable:false,enumerable:false,configurable:true});verifyProperty(obj.c,'name',{value:\"Declared\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "class Slot { static name(){} static length(a){} }assert.notSameValue(Slot.name,'Slot');verifyProperty(Slot.name,'name',{value:\"name\",writable:false,enumerable:false,configurable:true});verifyProperty(Slot.length,'length',{value:1,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const s=Symbol('test');class K { [s](x){} static [s](x,y){} }verifyProperty(K.prototype[s],'length',{value:1,writable:false,enumerable:false,configurable:true});verifyProperty(K[s],'length',{value:2,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var obj={};obj.work=function(){};assert(obj.work.name!=='work');verifyProperty(obj.work,'name',{value:\"\",writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var f=function q(){};var alias=f;verifyProperty(alias,'name',{value:\"q\",writable:false,enumerable:false,configurable:true});verifyProperty(f,'length',{value:0,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "var fn=x /*no terminator*/=>{};verifyProperty(fn,'length',{value:1,writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl
example : accepted "const obj={'\\uD83D\\uDE00'(){}};verifyProperty(obj,'😀',{writable:true,enumerable:true,configurable:true});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "const f=function g(){};verifyProperty(f,'name',{value:\"f\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var f;(f)=function(){};verifyProperty(f,'name',{value:\"f\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "function f(x,y=1,z){}verifyProperty(f,'length',{value:3,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var fn=()=>{};verifyProperty(fn,'name',{value:'fn',writable:true,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var fn=()=>{};verifyProperty(fn,'name',{value:'fn',writable:false,enumerable:true,configurable:true});" = false := by kernel_rfl
example : accepted "var fn=()=>{};verifyProperty(fn,'name',{value:'fn',writable:false,enumerable:false,configurable:false});" = false := by kernel_rfl
example : accepted "var target=function(){};var ref=target;verifyProperty(target,'name',{value:\"target\",writable:false,enumerable:false,configurable:true});verifyProperty(ref,'name',{value:\"target\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var alias={method(){}};var ref=alias;verifyProperty(alias,'method',{writable:true,enumerable:true,configurable:true});verifyProperty(ref,'method',{writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
example : accepted "var fn=()=>{};assert.notSameValue(fn.name,'fn');verifyProperty(fn,'length',{value:0,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "class Slot {static name(){}}verifyProperty(Slot,'name',{value:\"Slot\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var k=Symbol('');var obj={get [k](){}};verifyProperty(Object.getOwnPropertyDescriptor(obj,k).get,'name',{value:\"get \",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var obj={};obj.name=function(){};assert(obj.name.name!=='');verifyProperty(obj.name,'length',{value:0,writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

-- Duplicate formals, invalid arrow trailers and line terminators before =>.
example : accepted "var value=()=>{}.name;var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var arrow=(x)\n=>{};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "const a=x/*\r*/=>{};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var arrow=(x,x)=>{};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "function bad(x,x=1){}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var obj={set key(a,b){}};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "class Bad {static prototype(){}}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "class Bad {get field(a){}}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "const f;var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "class Bad{constructor(){}constructor(){}}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "const k=Symbol('x');const X=class k{[k](){}};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "function hazard(){throw 0;}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var Symbol=function(){};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var Object={};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var verifyProperty=function(){};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "const clash={x(){},x(){}};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var target={};target.__proto__=function(){};var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "function rest(...x){}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var x='not a symbol';class K{[x](){}}var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});" = false := by kernel_rfl
example : accepted "var fn=()=>{};" = false := by kernel_rfl
example : accepted "var fn=function(){};verifyProperty(fn,'name',{value:\"fn\",writable:false,enumerable:false,configurable:true});throw 1;" = false := by kernel_rfl


def outcomes (body : String) : Option (List Event) := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  return (← p.run).events

example : outcomes "var item=Symbol('q');class K{static set [item](x){}}verifyProperty(Object.getOwnPropertyDescriptor(K,item).set,'name',{value:'set [q]',writable:false,enumerable:false,configurable:true});" =
    some [.verified (ascii "name") (textValue (ascii "set [q]")) false false true] := by kernel_rfl

example : outcomes "const calc=(x,y=0,z)=>{};verifyProperty(calc,'length',{value:1,writable:false,enumerable:false,configurable:true});" =
    some [.verified (ascii "length") (FunctionMetadata.number 1) false false true] := by kernel_rfl

end Tests
end JsProof.Test262.FunctionMetadata
