import Test262SmTypedCoerce
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedCoerce.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def one (q : String) := ((lex q).toOption.bind (row "plainSet")).map fun x => x.1.good
example : one "function plainSet() { var callCount=0; var value = { valueOf(){ callCount\n++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();" = none := by kernel_rfl
example : one "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return\n1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();" = none := by kernel_rfl
example : one "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value assert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();" = none := by kernel_rfl
example : Row.good ⟨.plain,4294967295,none,2⟩ = true := by kernel_rfl
example : Row.good ⟨.plain,1,none,0⟩ = false := by kernel_rfl
example : Row.good ⟨.define true,20,some 0,3⟩ = false := by kernel_rfl

example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.set(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,desc),false);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = some true := by kernel_rfl
example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.set(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,desc),false);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = some false := by kernel_rfl
example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.set(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,desc),true);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = some false := by kernel_rfl
example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[1] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.set(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,desc),false);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = none := by kernel_rfl
example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.get(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,desc),false);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = none := by kernel_rfl
example : inspect "function plainSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) ta[0] = value\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) plainSet();\nfunction reflectSet() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.set(ta,0,value),true);\nassert.sameValue(callCount,N);\n}\nfor(var i=0; i<3; ++i) reflectSet();\nfunction defineProp() { var callCount=0; var value = { valueOf(){ callCount++; return 1; } };\nvar desc={value,writable:true,enumerable:true,configurable:true};\nvar N=6;var ta = new Int32Array(0);\nfor(var i=0; i<N; ++i) assert.sameValue(Reflect.defineProperty(ta,0,value),false);\nassert.sameValue(callCount,0);\n}\nfor(var i=0; i<3; ++i) defineProp();" = none := by kernel_rfl

end JsProof.Test262.SmTypedCoerce.Tests

#print axioms JsProof.Test262.SmTypedCoerce.lex
#print axioms JsProof.Test262.SmTypedCoerce.piece
#print axioms JsProof.Test262.SmTypedCoerce.scheme
#print axioms JsProof.Test262.SmTypedCoerce.Method
#print axioms JsProof.Test262.SmTypedCoerce.Row
#print axioms JsProof.Test262.SmTypedCoerce.Program
#print axioms JsProof.Test262.SmTypedCoerce.descriptor
#print axioms JsProof.Test262.SmTypedCoerce.hook
#print axioms JsProof.Test262.SmTypedCoerce.startLoop
#print axioms JsProof.Test262.SmTypedCoerce.increment
#print axioms JsProof.Test262.SmTypedCoerce.body
#print axioms JsProof.Test262.SmTypedCoerce.expected
#print axioms JsProof.Test262.SmTypedCoerce.row
#print axioms JsProof.Test262.SmTypedCoerce.parse
#print axioms JsProof.Test262.SmTypedCoerce.arg
#print axioms JsProof.Test262.SmTypedCoerce.holder
#print axioms JsProof.Test262.SmTypedCoerce.fields
#print axioms JsProof.Test262.SmTypedCoerce.literal
#print axioms JsProof.Test262.SmTypedCoerce.heap
#print axioms JsProof.Test262.SmTypedCoerce.dispatch
#print axioms JsProof.Test262.SmTypedCoerce.ops
#print axioms JsProof.Test262.SmTypedCoerce.support
#print axioms JsProof.Test262.SmTypedCoerce.cast
#print axioms JsProof.Test262.SmTypedCoerce.req
#print axioms JsProof.Test262.SmTypedCoerce.view
#print axioms JsProof.Test262.SmTypedCoerce.before
#print axioms JsProof.Test262.SmTypedCoerce.empty
#print axioms JsProof.Test262.SmTypedCoerce.Incremented
#print axioms JsProof.Test262.SmTypedCoerce.incremented
#print axioms JsProof.Test262.SmTypedCoerce.Applied
#print axioms JsProof.Test262.SmTypedCoerce.applied
#print axioms JsProof.Test262.SmTypedCoerce.Declined
#print axioms JsProof.Test262.SmTypedCoerce.declined
#print axioms JsProof.Test262.SmTypedCoerce.Method.calls
#print axioms JsProof.Test262.SmTypedCoerce.Method.comparison
#print axioms JsProof.Test262.SmTypedCoerce.Action
#print axioms JsProof.Test262.SmTypedCoerce.assertion
#print axioms JsProof.Test262.SmTypedCoerce.Event
#print axioms JsProof.Test262.SmTypedCoerce.moved
#print axioms JsProof.Test262.SmTypedCoerce.Row.expected
#print axioms JsProof.Test262.SmTypedCoerce.Row.hits
#print axioms JsProof.Test262.SmTypedCoerce.Row.bounds
#print axioms JsProof.Test262.SmTypedCoerce.Row.good
#print axioms JsProof.Test262.SmTypedCoerce.Visit
#print axioms JsProof.Test262.SmTypedCoerce.Visit.count
#print axioms JsProof.Test262.SmTypedCoerce.Invoke
#print axioms JsProof.Test262.SmTypedCoerce.Invocations
#print axioms JsProof.Test262.SmTypedCoerce.Invocations.total
#print axioms JsProof.Test262.SmTypedCoerce.invocation_iff
#print axioms JsProof.Test262.SmTypedCoerce.approved
#print axioms JsProof.Test262.SmTypedCoerce.Runs
#print axioms JsProof.Test262.SmTypedCoerce.approved_iff
#print axioms JsProof.Test262.SmTypedCoerce.no_commit
#print axioms JsProof.Test262.SmTypedCoerce.Pass
#print axioms JsProof.Test262.SmTypedCoerce.verified
#print axioms JsProof.Test262.SmTypedCoerce.Pass.replay
