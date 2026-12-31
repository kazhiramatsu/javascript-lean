import Test262SmTypedIncludes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedIncludes.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open SmTypedMethods
open JsProof.Test262
def data := SmTypedWalk.Input.literal [4,1]
def hit : Query := ⟨.number (.ofNat 4),none,true⟩
def miss : Query := ⟨.number (.ofNat 4),some (.ofNat 1),false⟩
example : checkQuery data hit = true := by kernel_rfl
example : checkQuery data miss = true := by kernel_rfl
example : checkQuery data {miss with expect:=true} = false := by kernel_rfl
example : checkQuery data {miss with start:=some (.ofInt (-4))} = false := by kernel_rfl
example : checkQuery data {hit with needle:=.text [52]} = false := by kernel_rfl
example : checkQuery (.direct 0) hit = false := by kernel_rfl
example : checkQuery data {hit with start:=some .negZero} = true := by kernel_rfl
example : calls [1] 1 [] = none := by kernel_rfl
example : parse [] = none := by kernel_rfl
example : raising [⟨.comma,false⟩] = none := by kernel_rfl
example : offset [⟨.number 5000,false⟩] = none := by kernel_rfl
example : query [⟨.number 1,false⟩,⟨.rp,false⟩,⟨.comma,false⟩,⟨.word "true",false⟩] = none := by kernel_rfl
example : (SmTypedShadow.shadow .poison).own SmTypedShadow.slot = some (.accessor (some 5) none false false) := by kernel_rfl

def synthetic := "var otherGlobal=$262.createRealm().global;\nfor(var constructor of anyTypedArrayConstructors){\nassert.sameValue(constructor.prototype.includes.length,1);\nassert.sameValue(new constructor([9,4]).includes(9),true);\nassert.sameValue(new constructor([9,4]).includes(9,-1),false);\nassert.sameValue(new constructor([9,4]).includes(4,2),false);\nassert.sameValue(new constructor([9,4]).includes(\"9\"),false);\nassert.sameValue(new constructor([9,4]).includes(9,-20),true);\nassert.sameValue(new constructor([9,4]).includes(9,0),true);\nassert.sameValue(new constructor([9,4]).includes(9,-0),true);\nassert.sameValue(new constructor([9,4]).includes(8),false);\nassert.sameValue(new constructor([9,4]).includes(9,1),false);\nassert.sameValue(new constructor([9,4]).includes(4,1),true);\nvar includes=otherGlobal[constructor.name].prototype.includes;\nassert.sameValue(includes.call(new constructor([9,4]),4),true);\nvar invalidReceivers=[undefined,null,1,false,\"\",Symbol(),[],{},/./,new Proxy(new constructor(),{})];\ninvalidReceivers.forEach(invalidReceiver=>{\nassert.throws(TypeError,()=>{constructor.prototype.includes.call(invalidReceiver);},\"Assert that reverse fails if this value is not a TypedArray\");\n});\nassert.sameValue(Object.defineProperty(new constructor([9,4]),\"length\",{get(){throw new Error(\"stop\");}}).includes(4),true);\n}"
elab "includesExample%" : term => do
  let .ok ts := lex synthetic | throwError "invalid synthetic source"
  let some p := parse ts | throwError "invalid synthetic program"
  return Lean.toExpr (ts,p)
def inputs : Runtime.Tokens × Program := includesExample%
example : lex synthetic = .ok inputs.1 := by kernel_rfl
example : parse inputs.1 = some inputs.2 := by kernel_rfl
theorem included0 : setup inputs.2 = true := by kernel_rfl
theorem included1 : pairAt inputs.2 0 = true := by kernel_rfl
theorem included2 : pairAt inputs.2 1 = true := by kernel_rfl
theorem included3 : pairAt inputs.2 2 = true := by kernel_rfl
theorem included4 : pairAt inputs.2 3 = true := by kernel_rfl
theorem included5 : pairAt inputs.2 4 = true := by kernel_rfl
theorem included6 : pairs 5 inputs.2.calls = [] := by kernel_rfl
theorem included7 : checkQuery inputs.2.input inputs.2.across = true := by kernel_rfl
theorem included8 : checkQuery inputs.2.input inputs.2.last = true := by kernel_rfl
theorem evaluated : approved inputs.2 = true :=
  assembled included0 included1 included2 included3 included4 included5 included6 included7 included8
example : approved {inputs.2 with arity:=2} = false := by kernel_rfl
example : approved {inputs.2 with calls:=[]} = false := by kernel_rfl


end JsProof.Test262.SmTypedIncludes.Tests

#print axioms JsProof.Test262.SmTypedMethods.Method
#print axioms JsProof.Test262.SmTypedMethods.members
#print axioms JsProof.Test262.SmTypedMethods.surface
#print axioms JsProof.Test262.SmTypedMethods.Header
#print axioms JsProof.Test262.SmTypedMethods.Method.header
#print axioms JsProof.Test262.SmTypedMethods.Method.dispatch
#print axioms JsProof.Test262.SmTypedMethods.Method.receiver
#print axioms JsProof.Test262.SmTypedMethods.Method.reject
#print axioms JsProof.Test262.SmTypedMethods.denies
#print axioms JsProof.Test262.SmTypedMethods.missing
#print axioms JsProof.Test262.SmTypedMethods.Rejected
#print axioms JsProof.Test262.SmTypedMethods.Method.rejected
#print axioms JsProof.Test262.SmTypedMethods.lengthStore
#print axioms JsProof.Test262.SmTypedMethods.plain
#print axioms JsProof.Test262.SmTypedMethods.installed
#print axioms JsProof.Test262.SmTypedMethods.Trap
#print axioms JsProof.Test262.SmTypedMethods.trapped
#print axioms JsProof.Test262.SmTypedMethods.snapshot
#print axioms JsProof.Test262.SmTypedMethods.poison
#print axioms JsProof.Test262.SmTypedMethods.memory
#print axioms JsProof.Test262.SmTypedMethods.Ready
#print axioms JsProof.Test262.SmTypedMethods.ready
#print axioms JsProof.Test262.SmTypedMethods.piece
#print axioms JsProof.Test262.SmTypedMethods.scheme
#print axioms JsProof.Test262.SmTypedMethods.lex
#print axioms JsProof.Test262.SmTypedMethods.Reader
#print axioms JsProof.Test262.SmTypedMethods.fields
#print axioms JsProof.Test262.SmTypedMethods.items
#print axioms JsProof.Test262.SmTypedMethods.rejectedCalls
#print axioms JsProof.Test262.SmTypedMethods.metadata
#print axioms JsProof.Test262.SmTypedMethods.foreign
#print axioms JsProof.Test262.SmTypedMethods.descriptor
#print axioms JsProof.Test262.SmTypedMethods.raising
#print axioms JsProof.Test262.SmTypedIncludes.entry
#print axioms JsProof.Test262.SmTypedIncludes.method
#print axioms JsProof.Test262.SmTypedIncludes.Query
#print axioms JsProof.Test262.SmTypedIncludes.Query.args
#print axioms JsProof.Test262.SmTypedIncludes.Query.call
#print axioms JsProof.Test262.SmTypedIncludes.checkQuery
#print axioms JsProof.Test262.SmTypedIncludes.Evaluated
#print axioms JsProof.Test262.SmTypedIncludes.evaluated
#print axioms JsProof.Test262.SmTypedIncludes.Immune
#print axioms JsProof.Test262.SmTypedIncludes.immune
#print axioms JsProof.Test262.SmTypedIncludes.Program
#print axioms JsProof.Test262.SmTypedIncludes.Program.input
#print axioms JsProof.Test262.SmTypedIncludes.approved
#print axioms JsProof.Test262.SmTypedIncludes.Checks
#print axioms JsProof.Test262.SmTypedIncludes.checks_iff
#print axioms JsProof.Test262.SmTypedIncludes.Task
#print axioms JsProof.Test262.SmTypedIncludes.task
#print axioms JsProof.Test262.SmTypedIncludes.Runs
#print axioms JsProof.Test262.SmTypedIncludes.approved_iff
#print axioms JsProof.Test262.SmTypedIncludes.each
#print axioms JsProof.Test262.SmTypedIncludes.piece
#print axioms JsProof.Test262.SmTypedIncludes.scheme
#print axioms JsProof.Test262.SmTypedIncludes.lex
#print axioms JsProof.Test262.SmTypedIncludes.sameValue
#print axioms JsProof.Test262.SmTypedIncludes.construct
#print axioms JsProof.Test262.SmTypedIncludes.offset
#print axioms JsProof.Test262.SmTypedIncludes.argument
#print axioms JsProof.Test262.SmTypedIncludes.query
#print axioms JsProof.Test262.SmTypedIncludes.invoke
#print axioms JsProof.Test262.SmTypedIncludes.first
#print axioms JsProof.Test262.SmTypedIncludes.calls
#print axioms JsProof.Test262.SmTypedIncludes.parse
#print axioms JsProof.Test262.SmTypedIncludes.Pass
#print axioms JsProof.Test262.SmTypedIncludes.verified
#print axioms JsProof.Test262.SmTypedIncludes.Pass.replay
#print axioms JsProof.Test262.SmTypedIncludes.pairs
#print axioms JsProof.Test262.SmTypedIncludes.pairAt
#print axioms JsProof.Test262.SmTypedIncludes.setup
#print axioms JsProof.Test262.SmTypedIncludes.prependPair
#print axioms JsProof.Test262.SmTypedIncludes.assembled
