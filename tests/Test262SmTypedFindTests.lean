import Test262SmTypedFind
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedFind.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open JsProof.Test262
open JsProof.Objects


def sample : List Datum := [.number .negZero,.number .posZero,.number (.ofNat 42),.number .nan]
example : SmTypedData.acceptsKind .float16 sample = true := by kernel_rfl
example : SmTypedData.acceptsKind .float32 sample = true := by kernel_rfl
example : SmTypedData.acceptsKind .float64 sample = true := by kernel_rfl
example : SmTypedData.acceptsKind .uint8 sample = false := by kernel_rfl
example : Condition.nan.evaluate (.number .nan) = true := by kernel_rfl
example : (Condition.same (.number .negZero)).evaluate (.number .posZero) = false := by kernel_rfl
example : (Condition.strict .posZero).evaluate (.number .negZero) = true := by kernel_rfl
example : (Condition.strict .nan).evaluate (.number .nan) = false := by kernel_rfl
example : arrow [⟨.arrow,true⟩] = none := by kernel_rfl
example : parse [] = none := by kernel_rfl
example : trial true false [⟨.word "assert",false⟩] = none := by kernel_rfl
example : predicate [⟨.word "Number",false⟩,⟨.dot,false⟩,⟨.word "isFinite",false⟩] = none := by kernel_rfl
example : invalid [] = none := by kernel_rfl
def sameZero (i : Nat) := Trial.mk true (.strict .posZero) (.number (.ofNat i))
example : (sameZero 1).check false sample SmTypedMethods.plain = false := by kernel_rfl
example : (sameZero 1).check true sample SmTypedMethods.plain = true := by kernel_rfl
example : (sameZero 0).check false sample SmTypedMethods.plain = true := by kernel_rfl
example : (sameZero 0).check true sample SmTypedMethods.plain = false := by kernel_rfl

def source := "const methods=[\"findLast\",\"findLastIndex\"];\nanyTypedArrayConstructors.forEach(constructor=>{methods.forEach(method=>{\nvar arr=new constructor([0,1,2]);\nObject.defineProperty(arr,\"length\",{get(){throw new Error(\"forbidden\");}});\nassert.sameValue(arr[method].length,1);\nassert.sameValue(arr[method](v=>v===2),2);\nassert.sameValue(arr[method](v=>v===4),method===\"findLast\"?undefined:-1);\nvar thisValues=[undefined,null,true,1,\"foo\",[],{},Symbol()];\nthisValues.forEach(thisArg=>assert.throws(TypeError,()=>arr[method].call(thisArg,()=>true)));\nassert.throws(TypeError,()=>arr[method]());\nassert.throws(TypeError,()=>arr[method](1));\n});});\nanyTypedArrayConstructors.filter(isFloatConstructor).forEach(constructor=>{\nvar arr=new constructor([-0,NaN,4,0]);\nassert.sameValue(arr.findLast(v=>Number.isNaN(v)),NaN);\nassert.sameValue(arr.findLastIndex(v=>Number.isNaN(v)),1);\nassert.sameValue(arr.findLast(v=>Object.is(v,-0)),-0);\nassert.sameValue(arr.findLastIndex(v=>Object.is(v,-0)),0);\nassert.sameValue(arr.findLast(v=>Object.is(v,0)),0);\nassert.sameValue(arr.findLastIndex(v=>Object.is(v,0)),3);\n})"
elab "findSample%" : term => do
  let .ok ts := lex source | throwError "invalid synthetic tokens"
  let some p := parse ts | throwError "invalid synthetic program"
  return Lean.toExpr (ts,p)
def inputs : Runtime.Tokens × Program := findSample%
example : lex source = .ok inputs.1 := by kernel_rfl
example : parse inputs.1 = some inputs.2 := by kernel_rfl
theorem checked0 : capacity inputs.2 = true := by kernel_rfl
theorem checked1 : firstInput inputs.2 = true := by kernel_rfl
theorem checked2 : checkPair inputs.2 false = true := by kernel_rfl
theorem checked3 : checkPair inputs.2 true = true := by kernel_rfl
theorem checked4 : floatsAt inputs.2 .float32 = true := by kernel_rfl
theorem checked5 : floatsAt inputs.2 .float64 = true := by kernel_rfl
theorem checked6 : floatsAt inputs.2 .float16 = true := by kernel_rfl
theorem checked7 : outcomes inputs.2 = true := by kernel_rfl
theorem evaluated : approved inputs.2 = true :=
  assembled checked0 checked1 checked2 checked3 checked4 checked5 checked6 checked7
example : checkPair {inputs.2 with guardName:=[]} false = false := by kernel_rfl
example : checkPair {inputs.2 with first:=.nan} true = false := by kernel_rfl
example : checkSpecial {inputs.2 with trials:=[]} = false := by kernel_rfl


end JsProof.Test262.SmTypedFind.Tests

#print axioms JsProof.Test262.SmTypedData.acceptsKind
#print axioms JsProof.Test262.SmTypedData.Admitted
#print axioms JsProof.Test262.SmTypedData.kind_iff
#print axioms JsProof.Test262.SmTypedData.fromLiteral
#print axioms JsProof.Test262.SmTypedData.wrapped
#print axioms JsProof.Test262.SmTypedData.physical
#print axioms JsProof.Test262.SmTypedData.Constructed
#print axioms JsProof.Test262.SmTypedData.construct
#print axioms JsProof.Test262.SmTypedData.Image
#print axioms JsProof.Test262.SmTypedData.Constructed.images
#print axioms JsProof.Test262.SmTypedData.floating
#print axioms JsProof.Test262.SmTypedData.floats
#print axioms JsProof.Test262.SmTypedData.selected
#print axioms JsProof.Test262.SmTypedData.selected_order
#print axioms JsProof.Test262.SmTypedData.selected_mem
#print axioms JsProof.Test262.SmTypedData.selected_base
#print axioms JsProof.Test262.SmTypedVisits.Fn
#print axioms JsProof.Test262.SmTypedVisits.getter
#print axioms JsProof.Test262.SmTypedVisits.plan
#print axioms JsProof.Test262.SmTypedVisits.Frame
#print axioms JsProof.Test262.SmTypedVisits.frame
#print axioms JsProof.Test262.SmTypedVisits.stable
#print axioms JsProof.Test262.SmTypedVisits.preserved
#print axioms JsProof.Test262.SmTypedVisits.agrees
#print axioms JsProof.Test262.SmTypedVisits.Executed
#print axioms JsProof.Test262.SmTypedVisits.execute
#print axioms JsProof.Test262.SmTypedVisits.standard
#print axioms JsProof.Test262.SmTypedVisits.Gate
#print axioms JsProof.Test262.SmTypedVisits.gate
#print axioms JsProof.Test262.SmTypedVisits.values
#print axioms JsProof.Test262.SmTypedVisits.eachBad
#print axioms JsProof.Test262.SmTypedVisits.group
#print axioms JsProof.Test262.SmTypedVisits.Wrong
#print axioms JsProof.Test262.SmTypedVisits.wrong
#print axioms JsProof.Test262.SmTypedFind.method
#print axioms JsProof.Test262.SmTypedFind.orderOf
#print axioms JsProof.Test262.SmTypedFind.Condition
#print axioms JsProof.Test262.SmTypedFind.Condition.evaluate
#print axioms JsProof.Test262.SmTypedFind.same_iff
#print axioms JsProof.Test262.SmTypedFind.nan_iff
#print axioms JsProof.Test262.SmTypedFind.signed_zero
#print axioms JsProof.Test262.SmTypedFind.Condition.apply
#print axioms JsProof.Test262.SmTypedFind.Trial
#print axioms JsProof.Test262.SmTypedFind.Trial.check
#print axioms JsProof.Test262.SmTypedFind.Search
#print axioms JsProof.Test262.SmTypedFind.search
#print axioms JsProof.Test262.SmTypedFind.Search.physical
#print axioms JsProof.Test262.SmTypedFilter.store
#print axioms JsProof.Test262.SmTypedFilter.subjects
#print axioms JsProof.Test262.SmTypedFilter.classify
#print axioms JsProof.Test262.SmTypedFilter.shown
#print axioms JsProof.Test262.SmTypedFilter.selectedExactly
#print axioms JsProof.Test262.SmTypedFilter.classifies
#print axioms JsProof.Test262.SmTypedFilter.correspondence
#print axioms JsProof.Test262.SmTypedFilter.filtered
#print axioms JsProof.Test262.SmTypedFilter.ForEach
#print axioms JsProof.Test262.SmTypedFilter.ordered
#print axioms JsProof.Test262.SmTypedFilter.Ordered
#print axioms JsProof.Test262.SmTypedFilter.Selection
#print axioms JsProof.Test262.SmTypedFilter.select
#print axioms JsProof.Test262.SmTypedFind.Program
#print axioms JsProof.Test262.SmTypedFind.Program.input
#print axioms JsProof.Test262.SmTypedFind.Program.initial
#print axioms JsProof.Test262.SmTypedFind.Program.fallback
#print axioms JsProof.Test262.SmTypedFind.checkPair
#print axioms JsProof.Test262.SmTypedFind.checkShell
#print axioms JsProof.Test262.SmTypedFind.checkSpecial
#print axioms JsProof.Test262.SmTypedFind.approved
#print axioms JsProof.Test262.SmTypedFind.Checks
#print axioms JsProof.Test262.SmTypedFind.checks_iff
#print axioms JsProof.Test262.SmTypedFind.Pair
#print axioms JsProof.Test262.SmTypedFind.pair
#print axioms JsProof.Test262.SmTypedFind.Floats
#print axioms JsProof.Test262.SmTypedFind.float
#print axioms JsProof.Test262.SmTypedFind.names
#print axioms JsProof.Test262.SmTypedFind.Runs
#print axioms JsProof.Test262.SmTypedFind.approved_iff
#print axioms JsProof.Test262.SmTypedFind.piece
#print axioms JsProof.Test262.SmTypedFind.scheme
#print axioms JsProof.Test262.SmTypedFind.lex
#print axioms JsProof.Test262.SmTypedFind.arrow
#print axioms JsProof.Test262.SmTypedFind.integer
#print axioms JsProof.Test262.SmTypedFind.datum
#print axioms JsProof.Test262.SmTypedFind.column
#print axioms JsProof.Test262.SmTypedFind.header
#print axioms JsProof.Test262.SmTypedFind.assertCall
#print axioms JsProof.Test262.SmTypedFind.indexed
#print axioms JsProof.Test262.SmTypedFind.strictTest
#print axioms JsProof.Test262.SmTypedFind.assertThrows
#print axioms JsProof.Test262.SmTypedFind.invalid
#print axioms JsProof.Test262.SmTypedFind.predicate
#print axioms JsProof.Test262.SmTypedFind.trial
#print axioms JsProof.Test262.SmTypedFind.trials
#print axioms JsProof.Test262.SmTypedFind.parse
#print axioms JsProof.Test262.SmTypedFind.capacity
#print axioms JsProof.Test262.SmTypedFind.firstInput
#print axioms JsProof.Test262.SmTypedFind.floatsAt
#print axioms JsProof.Test262.SmTypedFind.outcomes
#print axioms JsProof.Test262.SmTypedFind.assembled
#print axioms JsProof.Test262.SmTypedFind.Pass
#print axioms JsProof.Test262.SmTypedFind.verified
#print axioms JsProof.Test262.SmTypedFind.Pass.replay
#print axioms JsProof.Test262.SmTypedFind.Tests.checked0
#print axioms JsProof.Test262.SmTypedFind.Tests.checked1
#print axioms JsProof.Test262.SmTypedFind.Tests.checked2
#print axioms JsProof.Test262.SmTypedFind.Tests.checked3
#print axioms JsProof.Test262.SmTypedFind.Tests.checked4
#print axioms JsProof.Test262.SmTypedFind.Tests.checked5
#print axioms JsProof.Test262.SmTypedFind.Tests.checked6
#print axioms JsProof.Test262.SmTypedFind.Tests.checked7
#print axioms JsProof.Test262.SmTypedFind.Tests.evaluated
