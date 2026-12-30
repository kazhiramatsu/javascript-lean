import Test262ClassLabels
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassLabels.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example (n : Nat) : (active n).state = (n,n) := (counted_steps n).2.1
example : (Order.run Order.entry [⟨true,[]⟩,⟨false,[4]⟩,⟨true,[6]⟩]).ctor.own
    (GeneratorMeta.key "x") = some (.fresh (GeneratorMeta.num 3)) := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{static{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<3;i++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';}}assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,3,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = some true := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{x=()=>{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<0;i++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';};}new C().x();assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,0,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = some true := by kernel_rfl
example : inspect "var sequence=[];class C{static x=sequence.push('A');static{sequence.push('B');}static x=sequence.push('C');static{sequence.push('D');}}assert.sameValue(sequence[0],'A');assert.sameValue(sequence[1],'B');assert.sameValue(sequence[2],'C');assert.sameValue(sequence[3],'D');" = some true := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{x=()\n=>{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<1;i++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';};}new C().x();assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,1,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = none := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{static{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<3;i++){continueCount+=1;continue\narguments;}arguments:labelledStatement='done';}}assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,3,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = none := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{x=()=>{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<1;i\n++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';};}new C().x();assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,1,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = none := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{x=()=>{arguments:for(;;){breakCount+=1;break missing;}arguments:for(var i=0;i<2;i++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';};}new C().x();assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,2,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = none := by kernel_rfl
example : inspect "var breakCount=0;var continueCount=0;var labelledStatement;class C{static{arguments:for(;;){breakCount+=1;break arguments;}arguments:for(var i=0;i<9;i++){continueCount+=1;continue arguments;}arguments:labelledStatement='done';}}assert.sameValue(breakCount,1,\"a\");assert.sameValue(continueCount,10,\"b\");assert.sameValue(labelledStatement,'done',\"c\");" = some false := by kernel_rfl
example : inspect "var sequence=[];class C{static x=sequence.push('A');static{sequence.push('B');}static x=sequence.push('C');static{sequence.push('D');}}assert.sameValue(sequence[0],'A');assert.sameValue(sequence[1],'A');assert.sameValue(sequence[2],'C');assert.sameValue(sequence[3],'D');" = some false := by kernel_rfl
example : inspect "var sequence=[];class C{static x=sequence.push('A');static{sequence.push('B');}static x=sequence.push('C');static{sequence.push('D');}}assert.sameValue(sequence[0],'A');assert.sameValue(sequence[1],'B');assert.sameValue(sequence[3],'D');assert.sameValue(sequence[3],'D');" = some false := by kernel_rfl
example : inspect "var sequence=[];class C{x=sequence.push('A');static{sequence.push('B');}static x=sequence.push('C');static{sequence.push('D');}}assert.sameValue(sequence[0],'A');assert.sameValue(sequence[1],'B');assert.sameValue(sequence[2],'C');assert.sameValue(sequence[3],'D');" = none := by kernel_rfl

end JsProof.Test262.ClassLabels.Tests

#print axioms JsProof.Test262.ClassLabels.label
#print axioms JsProof.Test262.ClassLabels.preceding
#print axioms JsProof.Test262.ClassLabels.forever
#print axioms JsProof.Test262.ClassLabels.break_rank
#print axioms JsProof.Test262.ClassLabels.first_stop
#print axioms JsProof.Test262.ClassLabels.counted
#print axioms JsProof.Test262.ClassLabels.continue_rank
#print axioms JsProof.Test262.ClassLabels.steps
#print axioms JsProof.Test262.ClassLabels.counted_steps
#print axioms JsProof.Test262.ClassLabels.Numeric
#print axioms JsProof.Test262.ClassLabels.accurate
#print axioms JsProof.Test262.ClassLabels.Order.Item
#print axioms JsProof.Test262.ClassLabels.Order.Item.value
#print axioms JsProof.Test262.ClassLabels.Order.State
#print axioms JsProof.Test262.ClassLabels.Order.entry
#print axioms JsProof.Test262.ClassLabels.Order.nextData
#print axioms JsProof.Test262.ClassLabels.Order.nextArray
#print axioms JsProof.Test262.ClassLabels.Order.nextClass
#print axioms JsProof.Test262.ClassLabels.Order.add
#print axioms JsProof.Test262.ClassLabels.Order.run
#print axioms JsProof.Test262.ClassLabels.Order.Writable
#print axioms JsProof.Test262.ClassLabels.Order.Ready
#print axioms JsProof.Test262.ClassLabels.Order.initial
#print axioms JsProof.Test262.ClassLabels.Order.field_step
#print axioms JsProof.Test262.ClassLabels.Order.Step
#print axioms JsProof.Test262.ClassLabels.Order.kept
#print axioms JsProof.Test262.ClassLabels.Order.step
#print axioms JsProof.Test262.ClassLabels.Order.parent
#print axioms JsProof.Test262.ClassLabels.Order.world
#print axioms JsProof.Test262.ClassLabels.Order.Invoke
#print axioms JsProof.Test262.ClassLabels.Order.Stable
#print axioms JsProof.Test262.ClassLabels.Order.stable
#print axioms JsProof.Test262.ClassLabels.Order.resolve
#print axioms JsProof.Test262.ClassLabels.Order.advance
#print axioms JsProof.Test262.ClassLabels.Order.Issued
#print axioms JsProof.Test262.ClassLabels.Order.issued
#print axioms JsProof.Test262.ClassLabels.Order.count
#print axioms JsProof.Test262.ClassLabels.Order.Issued.preserved
#print axioms JsProof.Test262.ClassLabels.Order.Issued.final
#print axioms JsProof.Test262.ClassLabels.Order.split_run
#print axioms JsProof.Test262.ClassLabels.Order.retained
#print axioms JsProof.Test262.ClassLabels.Order.slot
#print axioms JsProof.Test262.ClassLabels.Order.Issued.last_field
#print axioms JsProof.Test262.ClassLabels.Order.Answer
#print axioms JsProof.Test262.ClassLabels.Order.check
#print axioms JsProof.Test262.ClassLabels.Order.valid
#print axioms JsProof.Test262.ClassLabels.Order.Checked
#print axioms JsProof.Test262.ClassLabels.Order.valid_iff
#print axioms JsProof.Test262.ClassLabels.Order.Checked.access
#print axioms JsProof.Test262.ClassLabels.Order.Checked.size
#print axioms JsProof.Test262.ClassLabels.Order.accepts
#print axioms JsProof.Test262.ClassLabels.Order.Ordered
#print axioms JsProof.Test262.ClassLabels.Order.order_iff
#print axioms JsProof.Test262.ClassLabels.Use
#print axioms JsProof.Test262.ClassLabels.contains
#print axioms JsProof.Test262.ClassLabels.distinctions
#print axioms JsProof.Test262.ClassLabels.Phase
#print axioms JsProof.Test262.ClassLabels.Class.shell
#print axioms JsProof.Test262.ClassLabels.Class.receiver
#print axioms JsProof.Test262.ClassLabels.Class.arrow
#print axioms JsProof.Test262.ClassLabels.Class.withField
#print axioms JsProof.Test262.ClassLabels.Class.prepared
#print axioms JsProof.Test262.ClassLabels.Class.field
#print axioms JsProof.Test262.ClassLabels.Class.Started
#print axioms JsProof.Test262.ClassLabels.Class.started
#print axioms JsProof.Test262.ClassLabels.Tests
#print axioms JsProof.Test262.ClassLabels.tests
#print axioms JsProof.Test262.ClassLabels.active
#print axioms JsProof.Test262.ClassLabels.Ran
#print axioms JsProof.Test262.ClassLabels.labels
#print axioms JsProof.Test262.ClassLabels.lex
#print axioms JsProof.Test262.ClassLabels.Program
#print axioms JsProof.Test262.ClassLabels.push
#print axioms JsProof.Test262.ClassLabels.elements
#print axioms JsProof.Test262.ClassLabels.assertion
#print axioms JsProof.Test262.ClassLabels.queries
#print axioms JsProof.Test262.ClassLabels.order
#print axioms JsProof.Test262.ClassLabels.labelName
#print axioms JsProof.Test262.ClassLabels.jump
#print axioms JsProof.Test262.ClassLabels.programBody
#print axioms JsProof.Test262.ClassLabels.message
#print axioms JsProof.Test262.ClassLabels.numberTest
#print axioms JsProof.Test262.ClassLabels.labelled
#print axioms JsProof.Test262.ClassLabels.parse
#print axioms JsProof.Test262.ClassLabels.approved
#print axioms JsProof.Test262.ClassLabels.Effects
#print axioms JsProof.Test262.ClassLabels.approved_iff
#print axioms JsProof.Test262.ClassLabels.Pass
#print axioms JsProof.Test262.ClassLabels.verified
#print axioms JsProof.Test262.ClassLabels.Pass.replay
