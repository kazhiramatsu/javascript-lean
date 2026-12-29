import Test262NumericRadix
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericRadix.Tests

open JsProof.Values

def source (s : String) := ((lex s).toOption.bind parse).map approved

example : source "for(var i=2; i<=36; i++){assert.sameValue(parseInt(\"10?\",i),i);}" = some true := by kernel_rfl
example : source "var R_digit=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"B\",\"c\",\"D\",\"e\",\"F\",\"g\",\"H\",\"i\",\"J\",\"k\",\"L\",\"m\",\"N\",\"o\",\"P\",\"q\",\"R\",\"s\",\"T\",\"u\",\"V\",\"w\",\"X\",\"y\",\"Z\"];for(var i=2; i<=36; i++){assert.sameValue(parseInt(R_digit[i-2]+\"?\",i),i-1);}" = some true := by kernel_rfl
example : source "var R_digit=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"B\",\"c\",\"D\",\"e\",\"F\",\"g\",\"H\",\"i\",\"J\",\"k\",\"L\",\"m\",\"N\",\"o\",\"P\",\"q\",\"R\",\"s\",\"T\",\"u\",\"V\",\"w\",\"X\",\"y\",\"Z\"];for(var i=2; i<=35; i++){assert.sameValue(parseInt(R_digit[i-2]+R_digit[i-1],i),i-1);}" = some true := by kernel_rfl
example : source "assert.sameValue(parseInt(\"001?\",2),1);\nassert.sameValue(parseInt(\"001?\",3),1);\nassert.sameValue(parseInt(\"001?\",4),1);\nassert.sameValue(parseInt(\"001?\",5),1);\nassert.sameValue(parseInt(\"001?\",6),1);\nassert.sameValue(parseInt(\"001?\",7),1);\nassert.sameValue(parseInt(\"001?\",8),1);\nassert.sameValue(parseInt(\"001?\",9),1);\nassert.sameValue(parseInt(\"001?\",10),Number(1));" = some true := by kernel_rfl
example : source "for(var i=2; i<=36; i++){assert.sameValue(parseInt(\"1?\",i),i);}" = some false := by kernel_rfl
example : source "var R_digit=[\"2\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"B\",\"c\",\"D\",\"e\",\"F\",\"g\",\"H\",\"i\",\"J\",\"k\",\"L\",\"m\",\"N\",\"o\",\"P\",\"q\",\"R\",\"s\",\"T\",\"u\",\"V\",\"w\",\"X\",\"y\",\"Z\"];for(var i=2; i<=36; i++){assert.sameValue(parseInt(R_digit[i-2]+\"?\",i),i-1);}" = some false := by kernel_rfl
example : source "var R_digit=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"B\",\"c\",\"D\",\"e\",\"F\",\"g\",\"H\",\"i\",\"J\",\"k\",\"L\",\"m\",\"N\",\"o\",\"P\",\"q\",\"R\",\"s\",\"T\",\"u\",\"V\",\"w\",\"X\",\"y\",\"Z\"];for(var i=2; i<=35; i++){assert.sameValue(parseInt(R_digit[i-1]+R_digit[i-1],i),i-1);}" = none := by kernel_rfl
example : source "var R_digit=[\"1\",\"2\",\"3\",\"4\",\"5\",\"6\",\"7\",\"8\",\"9\",\"a\",\"B\",\"c\",\"D\",\"e\",\"F\",\"g\",\"H\",\"i\",\"J\",\"k\",\"L\",\"m\",\"N\",\"o\",\"P\",\"q\",\"R\",\"s\",\"T\",\"u\",\"V\",\"w\",\"X\",\"y\",\"Z\"];for(var i=2; i<=36; i++){assert.sameValue(parseInt(R_digit[i-2]+R_digit[i-1],i),i-1);}" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"001?\",2),1);\nassert.sameValue(parseInt(\"001?\",3),1);\nassert.sameValue(parseInt(\"001?\",4),1);\nassert.sameValue(parseInt(\"001?\",5),1);\nassert.sameValue(parseInt(\"001?\",6),1);\nassert.sameValue(parseInt(\"001?\",7),1);\nassert.sameValue(parseInt(\"001?\",8),1);\nassert.sameValue(parseInt(\"001?\",9),1);\nassert.sameValue(parseInt(\"001?\",10),Number(2));" = some false := by kernel_rfl
example : source "assert.sameValue(parseInt(\"001?\",2),1);\nassert.sameValue(parseInt(\"001?\",3),1);\nassert.sameValue(parseInt(\"001?\",4),1);\nassert.sameValue(parseInt(\"001?\",5),1);\nassert.sameValue(parseInt(\"001?\",6),1);\nassert.sameValue(parseInt(\"001?\",7),1);\nassert.sameValue(parseInt(\"001?\",8),1);\nassert.sameValue(parseInt(\"001?\",9),1);\nassert.sameValue(parseInt(\"001?\",10),1);" = none := by kernel_rfl
example : source "assert.sameValue(parseInt(\"001?\",2),1);\nassert.sameValue(parseInt(\"001?\",3),1);\nassert.sameValue(parseInt(\"001?\",4),1);\nassert.sameValue(parseInt(\"001?\",5),1);\nassert.sameValue(parseInt(\"001?\",6),1);\nassert.sameValue(parseInt(\"001?\",7),1);\nassert.sameValue(parseInt(\"001?\",8),1);\nassert.sameValue(parseInt(\"001?\",9),1);\nassert.sameValue(parseInt(\"001?\",10),Number(1));;" = none := by kernel_rfl
example : source "for(var i=2; i<=36; i\n++){assert.sameValue(parseInt(\"10?\",i),i);}" = none := by kernel_rfl

def three : Event := ⟨[49,48],3,false,3⟩
def two : Event := ⟨[49,48],2,false,2⟩

example : three.call.eval NumericPrefix.reject = none := by kernel_rfl
example : three.call.eval NumericPrefix.literal = some (.ofNat 3) := by kernel_rfl
example : three.call.eval (fun _ n => some (n+1)) = some (.ofNat 4) := by kernel_rfl
example : two.call.eval (fun _ n => some (n+1)) = some (.ofNat 2) := by kernel_rfl
example : Event.check ⟨[49,48],3,false,4⟩ = false := by kernel_rfl
example : Event.check ⟨[48,120,70],16,false,15⟩ = true := by kernel_rfl
example : Event.check ⟨[45,48],10,true,0⟩ = true := by kernel_rfl
example : Event.check ⟨[45,48],10,false,0⟩ = false := by kernel_rfl
example : Event.check ⟨[49,65536],10,false,1⟩ = false := by kernel_rfl
example : signed true 0 = .negZero := by kernel_rfl

end JsProof.Test262.NumericRadix.Tests

#print axioms JsProof.Test262.NumericRadix.signed
#print axioms JsProof.Test262.NumericRadix.signed_pos
#print axioms JsProof.Test262.NumericRadix.signed_neg
#print axioms JsProof.Test262.NumericRadix.rounded
#print axioms JsProof.Test262.NumericRadix.radixOK
#print axioms JsProof.Test262.NumericRadix.through36
#print axioms JsProof.Test262.NumericRadix.int32_exact
#print axioms JsProof.Test262.NumericRadix.Event
#print axioms JsProof.Test262.NumericRadix.Event.call
#print axioms JsProof.Test262.NumericRadix.Event.Exact
#print axioms JsProof.Test262.NumericRadix.Event.literal_exact
#print axioms JsProof.Test262.NumericRadix.Event.selected
#print axioms JsProof.Test262.NumericRadix.Event.Good
#print axioms JsProof.Test262.NumericRadix.Event.invocation
#print axioms JsProof.Test262.NumericRadix.Event.observed
#print axioms JsProof.Test262.NumericRadix.Event.verified
#print axioms JsProof.Test262.NumericRadix.Event.verified_iff
#print axioms JsProof.Test262.NumericRadix.Event.check
#print axioms JsProof.Test262.NumericRadix.Event.checked
#print axioms JsProof.Test262.NumericRadix.Event.same
#print axioms JsProof.Test262.NumericRadix.Event.unconditional
#print axioms JsProof.Test262.NumericRadix.Event.not_prescribed
#print axioms JsProof.Test262.NumericRadix.Program
#print axioms JsProof.Test262.NumericRadix.Program.stop
#print axioms JsProof.Test262.NumericRadix.Program.counter
#print axioms JsProof.Test262.NumericRadix.Program.ready
#print axioms JsProof.Test262.NumericRadix.argument
#print axioms JsProof.Test262.NumericRadix.argument_index
#print axioms JsProof.Test262.NumericRadix.Program.event
#print axioms JsProof.Test262.NumericRadix.neighboring
#print axioms JsProof.Test262.NumericRadix.from_statement
#print axioms JsProof.Test262.NumericRadix.exact_offset
#print axioms JsProof.Test262.NumericRadix.Program.accept
#print axioms JsProof.Test262.NumericRadix.Program.Row
#print axioms JsProof.Test262.NumericRadix.Program.row_iff
#print axioms JsProof.Test262.NumericRadix.approved
#print axioms JsProof.Test262.NumericRadix.Good
#print axioms JsProof.Test262.NumericRadix.limits
#print axioms JsProof.Test262.NumericRadix.approved_iff
#print axioms JsProof.Test262.NumericRadix.Assumes
#print axioms JsProof.Test262.NumericRadix.exact_choice
#print axioms JsProof.Test262.NumericRadix.Invocation
#print axioms JsProof.Test262.NumericRadix.Exit
#print axioms JsProof.Test262.NumericRadix.Executes
#print axioms JsProof.Test262.NumericRadix.effects
#print axioms JsProof.Test262.NumericRadix.Program.event_r
#print axioms JsProof.Test262.NumericRadix.discretionary
#print axioms JsProof.Test262.NumericRadix.refuses_reject
#print axioms JsProof.Test262.NumericRadix.lex
#print axioms JsProof.Test262.NumericRadix.Read.pre
#print axioms JsProof.Test262.NumericRadix.Read.suffix
#print axioms JsProof.Test262.NumericRadix.Read.constant
#print axioms JsProof.Test262.NumericRadix.Read.index
#print axioms JsProof.Test262.NumericRadix.Read.indexed
#print axioms JsProof.Test262.NumericRadix.Read.number
#print axioms JsProof.Test262.NumericRadix.Read.assertions
#print axioms JsProof.Test262.NumericRadix.Read.statements
#print axioms JsProof.Test262.NumericRadix.parse
#print axioms JsProof.Test262.NumericRadix.Pass
#print axioms JsProof.Test262.NumericRadix.verified
#print axioms JsProof.Test262.NumericRadix.Pass.replay
#print axioms JsProof.Test262.NumericRadix.Pass.requires_policy
