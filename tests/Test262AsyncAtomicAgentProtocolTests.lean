import Test262AsyncAtomicAgent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicAgent.ProtocolTests

open GeneratorMeta (ascii)

def report (x : String) := "$262.agent.report(" ++ x ++ ");"
def leave := "$262.agent.leaving();});"
def tricky (native := true) (gate := false) :=
  let ctor := if native then "Error" else "Test262Error"
  let attempt := fun (n name : String) =>
    let args := if gate then "Symbol()," ++ name else "0,0n"
    "try{Atomics.waitAsync(i64a," ++ args ++ "," ++ name ++ ");}catch(error){status" ++ n ++
    "='" ++ n ++ "'+error.name;}"
  " " ++
    "const poisonedValueOf={valueOf(){throw new " ++ ctor ++ "('should not evaluate this code');}};" ++
    "const poisonedToPrimitive={[Symbol.toPrimitive](){throw new " ++ ctor ++
    "('passing a poisoned object using @@ToPrimitive');}};" ++
    "$262.agent.receiveBroadcast(function(sab){const i64a=new BigInt64Array(sab);" ++
    "Atomics.add(i64a,1,1n);let status1='';let status2='';" ++
    attempt "1" "poisonedValueOf" ++ attempt "2" "poisonedToPrimitive" ++
    report "status1" ++ report "status2" ++ leave

def worker (native gate : Bool) :=
  match AtomicAgent.child true .words (ascii (tricky native gate)) with
  | some body =>
    let label := if gate then "TypeError" else "Error"
    succeeds true ⟨.words,body,ascii ("1" ++ label),ascii ("2" ++ label),⟨.omitted,0⟩⟩
  | none => false

theorem nativeWorker : worker true false = true := by kernel_rfl
theorem symbolWorker : worker false true = true := by kernel_rfl
theorem rejectsMissingHandler : worker false false = false := by kernel_rfl

def expands (s : String) :=
  match lex s with
  | .error _ => false
  | .ok ts => (AtomicAgent.expand .decimal 4 true ts).isSome

theorem boundSubstitution : expands "`${value}`" = true := by kernel_rfl
theorem unknownSubstitution : expands "`${other}`" = false := by kernel_rfl
theorem unsupportedExpression : expands "`${value + 0}`" = false := by kernel_rfl

end JsProof.Test262.AsyncAtomicAgent.ProtocolTests

#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.nativeWorker
#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.symbolWorker
#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.rejectsMissingHandler
#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.boundSubstitution
#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.unknownSubstitution
#print axioms JsProof.Test262.AsyncAtomicAgent.ProtocolTests.unsupportedExpression
