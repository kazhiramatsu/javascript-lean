import JSourceCallPositionUnique
import JSourceCallReaderExamples

/-!
The two discarded or retained operands below have the same spelling.
Their two locations are selected independently. Whitespace in a loop
update affects its physical offsets, while the command ID stays fixed.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

def duplicate :=
  "(function(x){'use strict';return x;})(" ++ CallReader.omitted ++ "," ++ CallReader.omitted ++ ")"

def pair :=
  "(function(x){'use strict';x=true;for(;x;x=false){} " ++
    "for(;x;x = false){continue;}return x;})(this)"

theorem outer_call : callAt duplicate 1 = some ⟨0,1,37,117⟩ := by kernel_rfl
theorem first_operand : callAt duplicate 2 = some ⟨38,39,75,76⟩ := by kernel_rfl
theorem second_operand : callAt duplicate 3 = some ⟨78,79,115,116⟩ := by kernel_rfl
theorem missing_operand : callAt duplicate 4 = none := by kernel_rfl
theorem no_call : callAt "this" 1 = none := by kernel_rfl

theorem not_a_loop : loopAt pair 1 0 = none := by kernel_rfl
theorem first_loop : loopAt pair 1 1 = some ⟨33,38,40,41,42⟩ := by kernel_rfl
theorem second_loop : loopAt pair 1 2 = some ⟨51,56,58,60,62⟩ := by kernel_rfl
theorem nested_loop : loopAt many 3 0 = some ⟨128,133,135,136,137⟩ := by kernel_rfl

theorem nested_before (n : Nat) (s : Flow.World) :
    (first CallVisit.beforeReset n CallReader.examples (Flow.flag false) s).map
      (fun d => (d.probe.owner.number+1,d.focus)) = some (3,.test 0 false) := by rfl

theorem nested_after (n : Nat) (s : Flow.World) :
    (first CallVisit.beforeReset n CallReader.examples (Flow.flag true) s).map
      (fun d => (d.probe.owner.number+1,d.focus)) = some (3,.test 0 true) := by rfl

/-- Even matching words at the same offset cannot stand for two occurrences. -/
theorem no_reused_byte :
    checkBytes "x x" 0 [⟨.word "x",0,false⟩,⟨.word "x",0,false⟩] [.x,.x] = false := by rfl

theorem no_hidden_word :
    checkBytes "x x" 0 [⟨.word "x",2,false⟩] [.x] = false := by rfl

theorem no_wrong_byte :
    checkBytes "x" 0 [⟨.eq,0,false⟩] [.eq] = false := by rfl

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.outer_call
#print axioms JsProof.JSCert.Source.CallPosition.first_operand
#print axioms JsProof.JSCert.Source.CallPosition.second_operand
#print axioms JsProof.JSCert.Source.CallPosition.missing_operand
#print axioms JsProof.JSCert.Source.CallPosition.no_call
#print axioms JsProof.JSCert.Source.CallPosition.not_a_loop
#print axioms JsProof.JSCert.Source.CallPosition.first_loop
#print axioms JsProof.JSCert.Source.CallPosition.second_loop
#print axioms JsProof.JSCert.Source.CallPosition.nested_loop
#print axioms JsProof.JSCert.Source.CallPosition.nested_before
#print axioms JsProof.JSCert.Source.CallPosition.nested_after
#print axioms JsProof.JSCert.Source.CallPosition.no_reused_byte
#print axioms JsProof.JSCert.Source.CallPosition.no_hidden_word
#print axioms JsProof.JSCert.Source.CallPosition.no_wrong_byte
