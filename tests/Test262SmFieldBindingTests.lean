import Test262SmFieldBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmFieldBinding.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "{ class A { field = () => A; } assert.sameValue(new A().field(), A); const B=A; A=null; assert.sameValue(new B().field(), B); }" = some true := by kernel_rfl
example : inspect true "{ class A { field = () => A; } assert.sameValue(new A().field(), A); const B=A; A=null; assert.sameValue(new B().field(), B); }" = some false := by kernel_rfl
example : inspect true "{ let A=class Secret { static field=()=>eval(\"Secret\"); };\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = some true := by kernel_rfl
example : inspect false "{ let A=class Secret { static field=()=>eval(\"Secret\"); };\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = some false := by kernel_rfl
example : inspect true "{ let A=class Secret { static field=()=>eval(\"Secret\"); }\n\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = some true := by kernel_rfl
example : inspect true "{ let A=class Secret { static field=()=>eval(\"A\"); };\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = some false := by kernel_rfl
example : inspect true "{ let A=class A { static field=()=>eval(\"A\"); };\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = some true := by kernel_rfl
example : inspect false "{assert.throws(ReferenceError,()=>{let A=class{static field=A;};});}" = some true := by kernel_rfl
example : inspect true "{assert.throws(ReferenceError,()=>{let A=class{static field=eval(\"A\");};});}" = some true := by kernel_rfl
example : inspect true "{assert.throws(ReferenceError,()=>{let A=class{static field=eval(\"A,1\");};});}" = some false := by kernel_rfl
example : inspect false "{assert.throws(ReferenceError,()=>{let A=class A{static field=A;};});}" = some false := by kernel_rfl
example : inspect false "{assert.throws(ReferenceError,()=>{let A=class{field=A;};});}" = some false := by kernel_rfl
example : inspect false "{let A=class{static field=()=>A;};assert.sameValue(A.field(),A);}" = some true := by kernel_rfl
example : inspect false "{let A=class{static field=()=>A;};assert.sameValue(A.field(),A);const Y=A;A=null;assert.sameValue(Y.field(),Y);}" = some false := by kernel_rfl
example : inspect false "{let A=class Hidden{field=Hidden;};assert.sameValue(new A().field,A);}" = some true := by kernel_rfl
example : inspect true "{class Z{static field=eval(\"Z;\")};assert.sameValue(Z.field,Z);}" = some true := by kernel_rfl
example : inspect false "{ class A { field = () => A; } assert.sameValue(new A().field(), A); const A=A; A=null; assert.sameValue(new B().field(), B); }" = none := by kernel_rfl
example : inspect false "{ class A { field = () => A; } trick.sameValue(new A().field(), A); const B=A; A=null; assert.sameValue(new B().field(), B); }" = none := by kernel_rfl
example : inspect false "{ class A { field = () \n=> A; } assert.sameValue(new A().field(), A); const B=A; A=null; assert.sameValue(new B().field(), B); }" = none := by kernel_rfl
example : inspect false "{let A=class{field=()=>A;};assert.sameValue(A.field(),A);}" = none := by kernel_rfl
example : inspect true "{ let A=class Secret { static field=()=>(0,eval)(\"Secret\"); };\nassert.sameValue(A.field(),A); const B=A; A=null; assert.sameValue(B.field(),B); }" = none := by kernel_rfl
example : inspect false "{ class A { field = () => A; } assert.sameValue(new A().field(), A); const B=A; A=null; assert.sameValue(new B().field(), B); }f();" = none := by kernel_rfl
example : inspect false "" = none := by kernel_rfl

end JsProof.Test262.SmFieldBinding.Tests

#print axioms JsProof.Test262.SmFieldBinding.lex
#print axioms JsProof.Test262.SmFieldBinding.scheme
#print axioms JsProof.Test262.SmFieldBinding.piece
#print axioms JsProof.Test262.SmFieldBinding.Form
#print axioms JsProof.Test262.SmFieldBinding.Form.binding
#print axioms JsProof.Test262.SmFieldBinding.Term
#print axioms JsProof.Test262.SmFieldBinding.Term.dynamic
#print axioms JsProof.Test262.SmFieldBinding.Flow
#print axioms JsProof.Test262.SmFieldBinding.Case
#print axioms JsProof.Test262.SmFieldBinding.Program
#print axioms JsProof.Test262.SmFieldBinding.scriptBody
#print axioms JsProof.Test262.SmFieldBinding.decode
#print axioms JsProof.Test262.SmFieldBinding.Parsed
#print axioms JsProof.Test262.SmFieldBinding.decode_iff
#print axioms JsProof.Test262.SmFieldBinding.term
#print axioms JsProof.Test262.SmFieldBinding.header
#print axioms JsProof.Test262.SmFieldBinding.field
#print axioms JsProof.Test262.SmFieldBinding.assertion
#print axioms JsProof.Test262.SmFieldBinding.claims
#print axioms JsProof.Test262.SmFieldBinding.block
#print axioms JsProof.Test262.SmFieldBinding.blocks
#print axioms JsProof.Test262.SmFieldBinding.parse
#print axioms JsProof.Test262.SmFieldBinding.Phase
#print axioms JsProof.Test262.SmFieldBinding.Frame
#print axioms JsProof.Test262.SmFieldBinding.Frame.env
#print axioms JsProof.Test262.SmFieldBinding.read
#print axioms JsProof.Test262.SmFieldBinding.ready
#print axioms JsProof.Test262.SmFieldBinding.inner
#print axioms JsProof.Test262.SmFieldBinding.reassign
#print axioms JsProof.Test262.SmFieldBinding.local_alias
#print axioms JsProof.Test262.SmFieldBinding.inferred
#print axioms JsProof.Test262.SmFieldBinding.Term.label
#print axioms JsProof.Test262.SmFieldBinding.run
#print axioms JsProof.Test262.SmFieldBinding.engine
#print axioms JsProof.Test262.SmFieldBinding.transfer
#print axioms JsProof.Test262.SmFieldBinding.Direct
#print axioms JsProof.Test262.SmFieldBinding.performs
#print axioms JsProof.Test262.SmFieldBinding.Resolves
#print axioms JsProof.Test262.SmFieldBinding.run_iff
#print axioms JsProof.Test262.SmFieldBinding.gated
#print axioms JsProof.Test262.SmFieldBinding.captures
#print axioms JsProof.Test262.SmFieldBinding.k
#print axioms JsProof.Test262.SmFieldBinding.put
#print axioms JsProof.Test262.SmFieldBinding.NewField
#print axioms JsProof.Test262.SmFieldBinding.put_iff
#print axioms JsProof.Test262.SmFieldBinding.NewField.effects
#print axioms JsProof.Test262.SmFieldBinding.make
#print axioms JsProof.Test262.SmFieldBinding.make_iff
#print axioms JsProof.Test262.SmFieldBinding.made
#print axioms JsProof.Test262.SmFieldBinding.Case.binding
#print axioms JsProof.Test262.SmFieldBinding.Case.name
#print axioms JsProof.Test262.SmFieldBinding.Case.initial
#print axioms JsProof.Test262.SmFieldBinding.ctor
#print axioms JsProof.Test262.SmFieldBinding.pair
#print axioms JsProof.Test262.SmFieldBinding.Case.frame
#print axioms JsProof.Test262.SmFieldBinding.arrow
#print axioms JsProof.Test262.SmFieldBinding.newlyNamed
#print axioms JsProof.Test262.SmFieldBinding.Slot
#print axioms JsProof.Test262.SmFieldBinding.save
#print axioms JsProof.Test262.SmFieldBinding.Saved
#print axioms JsProof.Test262.SmFieldBinding.save_iff
#print axioms JsProof.Test262.SmFieldBinding.normal
#print axioms JsProof.Test262.SmFieldBinding.normal_iff
#print axioms JsProof.Test262.SmFieldBinding.init
#print axioms JsProof.Test262.SmFieldBinding.Initialized
#print axioms JsProof.Test262.SmFieldBinding.init_iff
#print axioms JsProof.Test262.SmFieldBinding.Initialized.data
#print axioms JsProof.Test262.SmFieldBinding.Initialized.captures
#print axioms JsProof.Test262.SmFieldBinding.instanceSlot
#print axioms JsProof.Test262.SmFieldBinding.Instance
#print axioms JsProof.Test262.SmFieldBinding.instance_iff
#print axioms JsProof.Test262.SmFieldBinding.Stored
#print axioms JsProof.Test262.SmFieldBinding.stored
#print axioms JsProof.Test262.SmFieldBinding.Instance.effects
#print axioms JsProof.Test262.SmFieldBinding.check
#print axioms JsProof.Test262.SmFieldBinding.Observed
#print axioms JsProof.Test262.SmFieldBinding.check_iff
#print axioms JsProof.Test262.SmFieldBinding.first
#print axioms JsProof.Test262.SmFieldBinding.First
#print axioms JsProof.Test262.SmFieldBinding.first_iff
#print axioms JsProof.Test262.SmFieldBinding.First.readable
#print axioms JsProof.Test262.SmFieldBinding.again
#print axioms JsProof.Test262.SmFieldBinding.Second
#print axioms JsProof.Test262.SmFieldBinding.again_iff
#print axioms JsProof.Test262.SmFieldBinding.sameError
#print axioms JsProof.Test262.SmFieldBinding.reject
#print axioms JsProof.Test262.SmFieldBinding.Rejected
#print axioms JsProof.Test262.SmFieldBinding.reject_iff
#print axioms JsProof.Test262.SmFieldBinding.Rejected.noField
#print axioms JsProof.Test262.SmFieldBinding.successes
#print axioms JsProof.Test262.SmFieldBinding.Succeeded
#print axioms JsProof.Test262.SmFieldBinding.successes_iff
#print axioms JsProof.Test262.SmFieldBinding.Case.accept
#print axioms JsProof.Test262.SmFieldBinding.CheckedCase
#print axioms JsProof.Test262.SmFieldBinding.present
#print axioms JsProof.Test262.SmFieldBinding.accept_iff
#print axioms JsProof.Test262.SmFieldBinding.approved
#print axioms JsProof.Test262.SmFieldBinding.Runs
#print axioms JsProof.Test262.SmFieldBinding.approved_iff
#print axioms JsProof.Test262.SmFieldBinding.Runs.each
#print axioms JsProof.Test262.SmFieldBinding.Pass
#print axioms JsProof.Test262.SmFieldBinding.verified
#print axioms JsProof.Test262.SmFieldBinding.Pass.replay
