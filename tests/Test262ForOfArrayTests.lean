import Test262ForOfArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Sparse.Tests

def accepted (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match read ts with
    | some tasks => check tasks
    | none => false
  | .error _ => false



def keys (literal n : String) :=
  "var array=[" ++ literal ++ "];var i=0;for(var value of array.keys()){" ++
  "assert.sameValue(value,i,'element at index '+i);i++;}" ++
  "assert.sameValue(i," ++ n ++ ",'Visits all elements');"

example : accepted (keys "true,,false," "3") = true := by kernel_rfl
example : accepted (keys "true,,false," "4") = false := by kernel_rfl

example : accepted (keys ",," "2") = true := by kernel_rfl
example : accepted (keys ",," "0") = false := by kernel_rfl
example : accepted (keys "true false" "2") = false := by kernel_rfl
example : accepted (keys "true" "1" ++ "i++;") = false := by kernel_rfl

def fields (rhs : String) :=
  "var array=[,];var i=0;for(var value of array.entries()){" ++
  "assert.sameValue(value[0],i,'element at index '+i+': value (array key)');" ++
  "assert.sameValue(value[1]," ++ rhs ++ ",'element at index '+i+': value (array value)');" ++
  "assert.sameValue(value.length,2,'element at index '+i+': value (array length)');" ++
  "i++;}assert.sameValue(i,1,'Visits all elements');"
example : accepted (fields "array[i]") = true := by kernel_rfl
example : accepted (fields "array[0]") = false := by kernel_rfl
example : accepted (fields "i") = false := by kernel_rfl

def abrupt (gap k n : String) :=
  "var array=[];var iterationCount=0;Object.defineProperty(array,'" ++ k ++
  "',{get:function(){throw" ++ gap ++ "new Test262Error();}});" ++
  "assert.throws(Test262Error,function(){for(var value of array){iterationCount+=1;}});" ++
  "assert.sameValue(iterationCount," ++ n ++ ",'The loop body is not evaluated');"
example : accepted (abrupt " " "0" "0") = true := by kernel_rfl
example : accepted (abrupt "\n" "0" "0") = false := by kernel_rfl
example : accepted (abrupt " " "1" "0") = false := by kernel_rfl
example : accepted (abrupt " " "0" "1") = false := by kernel_rfl

example : (Objects.Arrays.build (some 1) 1 [none]).own (Objects.Assign.indexKey 0) =
    none := by kernel_rfl
example : (Objects.Arrays.build (some 1) 1 [some .undef]).own (Objects.Assign.indexKey 0) =
    some (.fresh .undef) := by kernel_rfl


end JsProof.Test262.ForOf.Sparse.Tests

#print axioms JsProof.Test262.ForOf.Sparse.Slots
#print axioms JsProof.Test262.ForOf.Sparse.Atom
#print axioms JsProof.Test262.ForOf.Sparse.number
#print axioms JsProof.Test262.ForOf.Sparse.Getter
#print axioms JsProof.Test262.ForOf.Sparse.Store
#print axioms JsProof.Test262.ForOf.Sparse.realm
#print axioms JsProof.Test262.ForOf.Sparse.access
#print axioms JsProof.Test262.ForOf.Sparse.receiver
#print axioms JsProof.Test262.ForOf.Sparse.error
#print axioms JsProof.Test262.ForOf.Sparse.calls
#print axioms JsProof.Test262.ForOf.Sparse.failure
#print axioms JsProof.Test262.ForOf.Sparse.Literal
#print axioms JsProof.Test262.ForOf.Sparse.build
#print axioms JsProof.Test262.ForOf.Sparse.Read
#print axioms JsProof.Test262.ForOf.Sparse.hole
#print axioms JsProof.Test262.ForOf.Sparse.data
#print axioms JsProof.Test262.ForOf.Sparse.slot_read
#print axioms JsProof.Test262.ForOf.Sparse.read_executable
#print axioms JsProof.Test262.ForOf.Sparse.getter
#print axioms JsProof.Test262.ForOf.Sparse.empty
#print axioms JsProof.Test262.ForOf.Sparse.install
#print axioms JsProof.Test262.ForOf.Sparse.installed
#print axioms JsProof.Test262.ForOf.Sparse.Method
#print axioms JsProof.Test262.ForOf.Sparse.Method.key
#print axioms JsProof.Test262.ForOf.Sparse.pair
#print axioms JsProof.Test262.ForOf.Sparse.pair_fields
#print axioms JsProof.Test262.ForOf.Sparse.Result
#print axioms JsProof.Test262.ForOf.Sparse.item
#print axioms JsProof.Test262.ForOf.Sparse.finish
#print axioms JsProof.Test262.ForOf.Sparse.step
#print axioms JsProof.Test262.ForOf.Sparse.Pull
#print axioms JsProof.Test262.ForOf.Sparse.Pull.computes
#print axioms JsProof.Test262.ForOf.Sparse.Pull.unique
#print axioms JsProof.Test262.ForOf.Sparse.key_skips
#print axioms JsProof.Test262.ForOf.Sparse.getter_difference
#print axioms JsProof.Test262.ForOf.Sparse.step_iff
#print axioms JsProof.Test262.ForOf.Sparse.Probe
#print axioms JsProof.Test262.ForOf.Sparse.Compared
#print axioms JsProof.Test262.ForOf.Sparse.equal
#print axioms JsProof.Test262.ForOf.Sparse.observations
#print axioms JsProof.Test262.ForOf.Sparse.Inspected
#print axioms JsProof.Test262.ForOf.Sparse.Inspected.equal_values
#print axioms JsProof.Test262.ForOf.Sparse.elementAt
#print axioms JsProof.Test262.ForOf.Sparse.literal_step
#print axioms JsProof.Test262.ForOf.Sparse.Log
#print axioms JsProof.Test262.ForOf.Sparse.trace
#print axioms JsProof.Test262.ForOf.Sparse.Walk
#print axioms JsProof.Test262.ForOf.Sparse.literal_walk
#print axioms JsProof.Test262.ForOf.Sparse.Walk.final
#print axioms JsProof.Test262.ForOf.Sparse.trace_length
#print axioms JsProof.Test262.ForOf.Sparse.width
#print axioms JsProof.Test262.ForOf.Sparse.callsIn
#print axioms JsProof.Test262.ForOf.Sparse.trace_count
#print axioms JsProof.Test262.ForOf.Sparse.hole_distinction
#print axioms JsProof.Test262.ForOf.Sparse.Program
#print axioms JsProof.Test262.ForOf.Sparse.atom
#print axioms JsProof.Test262.ForOf.Sparse.slots
#print axioms JsProof.Test262.ForOf.Sparse.counter
#print axioms JsProof.Test262.ForOf.Sparse.danger
#print axioms JsProof.Test262.ForOf.Sparse.method
#print axioms JsProof.Test262.ForOf.Sparse.indexed
#print axioms JsProof.Test262.ForOf.Sparse.compareFields
#print axioms JsProof.Test262.ForOf.Sparse.assertions
#print axioms JsProof.Test262.ForOf.Sparse.read
#print axioms JsProof.Test262.ForOf.Sparse.Aborted
#print axioms JsProof.Test262.ForOf.Sparse.abort_exists
#print axioms JsProof.Test262.ForOf.Sparse.Proven
#print axioms JsProof.Test262.ForOf.Sparse.check
#print axioms JsProof.Test262.ForOf.Sparse.check_iff
#print axioms JsProof.Test262.ForOf.Sparse.Pass
#print axioms JsProof.Test262.ForOf.Sparse.pass_both
#print axioms JsProof.Test262.ForOf.Sparse.replay
