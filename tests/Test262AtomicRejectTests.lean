import Test262AtomicReject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicReject.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p




def sample (method args message : String) (field := "name")
    (line := " ") (err := "TypeError") (extra := "") :=
  "testWithNonAtomicsFriendlyTypedArrayConstructors((TA,makeCtorArg)" ++ line ++
  "=>{const buffer=makeCtorArg(4);const view=new TA(buffer);assert.throws(" ++ err ++
  ",function(){Atomics." ++ method ++ "(view," ++ args ++ ");}," ++
  "\u0060Atomics." ++ method ++ "(new ${TA." ++ field ++ "}(buffer), " ++ message ++
  ") throws TypeError" ++ extra ++ "\u0060);});"

example : test (sample "xor" "0,1" "0, 1") = true := by kernel_rfl
example : test (sample "load" "0" "0") true = true := by kernel_rfl
example : test (sample "compareExchange" "0,0,0" "0, 0, 0") = true := by kernel_rfl
example : test (sample "xor" "0,1" "0, 0") = false := by kernel_rfl
example : test (sample "load" "0,1" "0") = false := by kernel_rfl
example : test (sample "notify" "0,1" "0, 1") = false := by kernel_rfl
example : test (sample "load" "0" "0" "prototype") = false := by kernel_rfl
example : test (sample "load" "0" "0" "name" "\n") = false := by kernel_rfl
example : test (sample "load" "0" "0" "name" "" "RangeError") = false := by kernel_rfl
example : test (sample "add" "0,1" "0, 1" "name" "" "TypeError" "${TA.name}") = false :=
  by kernel_rfl
example : test (sample "add" "0,1" "0, 1" ++ "tail();") = false := by kernel_rfl
example : test (sample "and" "0,1" "0, 1" "name" "" "TypeError" "\\xAZ") = false :=
  by kernel_rfl


end JsProof.Test262.AtomicReject.Tests

#print axioms JsProof.Test262.AtomicReject.Program
#print axioms JsProof.Test262.AtomicReject.arguments
#print axioms JsProof.Test262.AtomicReject.headText
#print axioms JsProof.Test262.AtomicReject.tailText
#print axioms JsProof.Test262.AtomicReject.Program.ready
#print axioms JsProof.Test262.AtomicReject.Program.diagnostic
#print axioms JsProof.Test262.AtomicReject.elements
#print axioms JsProof.Test262.AtomicReject.makers
#print axioms JsProof.Test262.AtomicReject.positions
#print axioms JsProof.Test262.AtomicReject.reports
#print axioms JsProof.Test262.AtomicReject.run
#print axioms JsProof.Test262.AtomicReject.Runs
#print axioms JsProof.Test262.AtomicReject.run_iff
#print axioms JsProof.Test262.AtomicReject.Runs.count
#print axioms JsProof.Test262.AtomicReject.invalid
#print axioms JsProof.Test262.AtomicReject.target
#print axioms JsProof.Test262.AtomicReject.rejects
#print axioms JsProof.Test262.AtomicReject.Runs.effect
#print axioms JsProof.Test262.AtomicReject.lex
#print axioms JsProof.Test262.AtomicReject.args
#print axioms JsProof.Test262.AtomicReject.message
#print axioms JsProof.Test262.AtomicReject.readProgram
#print axioms JsProof.Test262.AtomicReject.parse
#print axioms JsProof.Test262.AtomicReject.consumed
#print axioms JsProof.Test262.AtomicReject.succeeds
#print axioms JsProof.Test262.AtomicReject.check
#print axioms JsProof.Test262.AtomicReject.Effects
#print axioms JsProof.Test262.AtomicReject.succeeds_iff
#print axioms JsProof.Test262.AtomicReject.check_iff
#print axioms JsProof.Test262.AtomicReject.Pass
#print axioms JsProof.Test262.AtomicReject.pass_both
#print axioms JsProof.Test262.AtomicReject.pass_sloppy
#print axioms JsProof.Test262.AtomicReject.pass_strict
#print axioms JsProof.Test262.AtomicReject.replay
#print axioms JsProof.Test262.AtomicReject.Pass.observes
