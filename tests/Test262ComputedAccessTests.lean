import Test262ComputedAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedAccess.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem overwrittenGetter :
    test "class C2 { get x(){throw new Test262Error('stale');} get ['x'](){return 'done';} } assert.sameValue(new C2().x,'done','live');" = true := by kernel_rfl

theorem threeWrites :
    test "var calls=0;var s=Symbol();var B={set b(_){calls++;},set [3](_){calls++;},set [s](_){calls++}}; B.b='a';B[s]=s;B[3]=2;assert.sameValue(calls,3,'all');" = true := by kernel_rfl

theorem noThrowOnOld :
    test "var calls=0;class C { set a(_){calls++;} set ['a'](_){throw new Test262Error('latest');} } new C().a=3;assert.sameValue(calls,1,'denied');" = false := by kernel_rfl

theorem resetAndRepeat :
    test "var calls=0;class C{set x(_){calls++;}}new C().x=1;assert.sameValue(calls,1,'x');calls=0;class C2{set ['y'](_){calls++}}new C2().y=2;assert.sameValue(calls,1,'y');" = true := by kernel_rfl

theorem noDuplicateBinding :
    test "var A={get [0](){return 1;}};assert.sameValue(A[0],1,'one');var A={get [1](){return 2;}};assert.sameValue(A[1],2,'two');" = false := by kernel_rfl

theorem getterReturnsSymbol :
    test "var s=Symbol();var A={get [s](){return s;}};assert.sameValue(A[s],s,'same symbol');" = true := by kernel_rfl

theorem noMissingSymbol :
    test "var A={get [s](){return s;}};assert.sameValue(A[s],s,'undeclared');" = false := by kernel_rfl

theorem noStaleReturn :
    test "var A={get b(){return 1;},get ['b'](){return 3;}};assert.sameValue(A.b,1,'stale');" = false := by kernel_rfl

theorem noExtraWrite :
    test "var calls=0;var A={set b(_){calls++;}};A.b=1;A.b=2;assert.sameValue(calls,1,'wrong');" = false := by kernel_rfl

theorem postLine :
    test "var calls=0;var A={set b(_){calls\n++;}};A.b=1;assert.sameValue(calls,1,'wrong');" = false := by kernel_rfl

theorem wrongSource :
    test "class C2 { get x(){return 2;} } assert.sameValue(new C().x,2,'wrong receiver');" = false := by kernel_rfl


end JsProof.Test262.ComputedAccess.Tests

#print axioms JsProof.Test262.ComputedAccess.lex
#print axioms JsProof.Test262.ComputedAccess.value
#print axioms JsProof.Test262.ComputedAccess.key
#print axioms JsProof.Test262.ComputedAccess.Code
#print axioms JsProof.Test262.ComputedAccess.Entry
#print axioms JsProof.Test262.ComputedAccess.Operation
#print axioms JsProof.Test262.ComputedAccess.Group
#print axioms JsProof.Test262.ComputedAccess.Program
#print axioms JsProof.Test262.ComputedAccess.Read.take
#print axioms JsProof.Test262.ComputedAccess.Read.number
#print axioms JsProof.Test262.ComputedAccess.Read.text
#print axioms JsProof.Test262.ComputedAccess.Read.word
#print axioms JsProof.Test262.ComputedAccess.Read.atom
#print axioms JsProof.Test262.ComputedAccess.Read.plain
#print axioms JsProof.Test262.ComputedAccess.Read.bracket
#print axioms JsProof.Test262.ComputedAccess.Read.property
#print axioms JsProof.Test262.ComputedAccess.Read.access
#print axioms JsProof.Test262.ComputedAccess.Read.same
#print axioms JsProof.Test262.ComputedAccess.Read.finish
#print axioms JsProof.Test262.ComputedAccess.Read.noLine
#print axioms JsProof.Test262.ComputedAccess.Read.prologue
#print axioms JsProof.Test262.ComputedAccess.Read.code
#print axioms JsProof.Test262.ComputedAccess.Read.entry
#print axioms JsProof.Test262.ComputedAccess.Read.entries
#print axioms JsProof.Test262.ComputedAccess.Read.binding
#print axioms JsProof.Test262.ComputedAccess.Read.receiver
#print axioms JsProof.Test262.ComputedAccess.Read.reads
#print axioms JsProof.Test262.ComputedAccess.Read.writes
#print axioms JsProof.Test262.ComputedAccess.Read.groups
#print axioms JsProof.Test262.ComputedAccess.parse
#print axioms JsProof.Test262.ComputedAccess.Event
#print axioms JsProof.Test262.ComputedAccess.State
#print axioms JsProof.Test262.ComputedAccess.Store
#print axioms JsProof.Test262.ComputedAccess.push
#print axioms JsProof.Test262.ComputedAccess.touched
#print axioms JsProof.Test262.ComputedAccess.invoke
#print axioms JsProof.Test262.ComputedAccess.accessor
#print axioms JsProof.Test262.ComputedAccess.last
#print axioms JsProof.Test262.ComputedAccess.put
#print axioms JsProof.Test262.ComputedAccess.Layout
#print axioms JsProof.Test262.ComputedAccess.begin
#print axioms JsProof.Test262.ComputedAccess.define
#print axioms JsProof.Test262.ComputedAccess.build
#print axioms JsProof.Test262.ComputedAccess.receiver
#print axioms JsProof.Test262.ComputedAccess.Layout.accessor
#print axioms JsProof.Test262.ComputedAccess.candidate
#print axioms JsProof.Test262.ComputedAccess.selected
#print axioms JsProof.Test262.ComputedAccess.Selected
#print axioms JsProof.Test262.ComputedAccess.selected_iff
#print axioms JsProof.Test262.ComputedAccess.Selected.getter
#print axioms JsProof.Test262.ComputedAccess.Selected.setter
#print axioms JsProof.Test262.ComputedAccess.Selected.excludes_error
#print axioms JsProof.Test262.ComputedAccess.setter_effect
#print axioms JsProof.Test262.ComputedAccess.act
#print axioms JsProof.Test262.ComputedAccess.Step
#print axioms JsProof.Test262.ComputedAccess.Step.replay
#print axioms JsProof.Test262.ComputedAccess.act_iff
#print axioms JsProof.Test262.ComputedAccess.Step.getter
#print axioms JsProof.Test262.ComputedAccess.Step.setter
#print axioms JsProof.Test262.ComputedAccess.fold
#print axioms JsProof.Test262.ComputedAccess.Steps
#print axioms JsProof.Test262.ComputedAccess.fold_iff
#print axioms JsProof.Test262.ComputedAccess.Steps.each
#print axioms JsProof.Test262.ComputedAccess.reset
#print axioms JsProof.Test262.ComputedAccess.perform
#print axioms JsProof.Test262.ComputedAccess.Performed
#print axioms JsProof.Test262.ComputedAccess.perform_iff
#print axioms JsProof.Test262.ComputedAccess.initial
#print axioms JsProof.Test262.ComputedAccess.run
#print axioms JsProof.Test262.ComputedAccess.check
#print axioms JsProof.Test262.ComputedAccess.Effects
#print axioms JsProof.Test262.ComputedAccess.check_iff
#print axioms JsProof.Test262.ComputedAccess.Effects.every
#print axioms JsProof.Test262.ComputedAccess.Pass
#print axioms JsProof.Test262.ComputedAccess.pass_both
#print axioms JsProof.Test262.ComputedAccess.replay
#print axioms JsProof.Test262.ComputedAccess.Tests.overwrittenGetter
#print axioms JsProof.Test262.ComputedAccess.Tests.threeWrites
#print axioms JsProof.Test262.ComputedAccess.Tests.noThrowOnOld
#print axioms JsProof.Test262.ComputedAccess.Tests.resetAndRepeat
#print axioms JsProof.Test262.ComputedAccess.Tests.noDuplicateBinding
#print axioms JsProof.Test262.ComputedAccess.Tests.getterReturnsSymbol
#print axioms JsProof.Test262.ComputedAccess.Tests.noMissingSymbol
#print axioms JsProof.Test262.ComputedAccess.Tests.noStaleReturn
#print axioms JsProof.Test262.ComputedAccess.Tests.noExtraWrite
#print axioms JsProof.Test262.ComputedAccess.Tests.postLine
#print axioms JsProof.Test262.ComputedAccess.Tests.wrongSource
