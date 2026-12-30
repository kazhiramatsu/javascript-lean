import Test262ErmCombined
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmCombined.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : ((lex "let generatorBodyValues=[];function* gen(){using x={value:7,[Symbol.dispose](){generatorBodyValues.push(5);}};yield\nx;}(function TestgeneratorBodyValues(){let iter=gen();iter.next();iter.next();generatorBodyValues.push(8);})();assert.compareArray(generatorBodyValues,[5,8]);").toOption.bind Decode.generator).isSome = false := by kernel_rfl
example : ((lex "let generatorBodyValues=[];function* gen(){using x={value:7,[Symbol.dispose](){generatorBodyValues.push(5);}};yield x;}(function TestgeneratorBodyValues(){let iter=gen();iter.next();generatorBodyValues.push(8);})();assert.compareArray(generatorBodyValues,[5,8]);").toOption.bind Decode.generator).isSome = false := by kernel_rfl
example : ((lex "let generatorBodyValues=[];function* gen(){using x={value:7,[Symbol.dispose](){generatorBodyValues.push(5);}};yield x;}(function TestgeneratorBodyValues(){let iter=gen();iter.next(3);iter.next();generatorBodyValues.push(8);})();assert.compareArray(generatorBodyValues,[5,8]);").toOption.bind Decode.generator).isSome = false := by kernel_rfl
example : ((lex "let classStaticBlockBodyValues=[];class staticBlockClass{using x={value:7,[Symbol.dispose](){classStaticBlockBodyValues.push(5);}};}}(function TestclassStaticBlockBodyValues(){let example=new staticBlockClass();})();assert.compareArray(classStaticBlockBodyValues,[5]);").toOption.bind Decode.staticBlock).isSome = false := by kernel_rfl
example : ((lex "let derivedConstructorValues=[];class baseClass{constructor(){derivedConstructorValues.push(6);}}class subClass extends baseClass{constructor(){try{using x={value:7,[Symbol.dispose](){derivedConstructorValues.push(5);}};}catch(e){return;}finally{this;}}}(function TestderivedConstructorValues(){let example=new subClass();})();assert.compareArray(derivedConstructorValues,[5,6]);").toOption.bind Decode.derived).isSome = false := by kernel_rfl
example : ((lex "let derivedConstructorValues=[];class baseClass{constructor(){derivedConstructorValues.push(6);}}class subClass extends baseClass{constructor(){try{using x={value:7,[Symbol.dispose](){derivedConstructorValues.push(5);}};}catch(e){return;}catch{super();}}}(function TestderivedConstructorValues(){let example=new subClass();})();assert.compareArray(derivedConstructorValues,[5,6]);").toOption.bind Decode.derived).isSome = false := by kernel_rfl
example : ((lex "let values=[];function TestInvalid(){{using\nx={value:8};values.push(3);}}assert.throws(TypeError,TestInvalid,'guard');").toOption.bind Decode.without).isSome = false := by kernel_rfl
example : ((lex "let values=[];function TestInvalid(){{using x={value:8};values.push(3);}}assert.throws(ReferenceError,TestInvalid,'guard');").toOption.bind Decode.without).isSome = false := by kernel_rfl
example : (cycle ⟨.keys,.index 7,[.index 0,.index 1,.index 7]⟩ ErmSync.realm).isSome = false := by kernel_rfl
example : (cycle ⟨.values,.index 7,[.text [48],.text [49],.index 7]⟩ ErmSync.realm).isSome = false := by kernel_rfl
example : (generator ⟨⟨5,7⟩,9,[9,7]⟩ ErmSync.realm).isSome = false := by kernel_rfl
example : (derivedBody ⟨⟨1,11⟩,12,[12,11]⟩ ErmSync.realm).isSome = false := by kernel_rfl
example : (body ⟨⟨6,9⟩,⟨1,4⟩,[9,4]⟩ ErmSync.realm).isSome = false := by kernel_rfl
def synthetic : String := "let blockValues=[];(function TestblockValues(){{using x={value:7,[Symbol.dispose](){blockValues.push(5);}};blockValues.push(9);}})();assert.compareArray(blockValues,[9,5]);\nlet forStatementValues=[];(function TestforStatementValues(){for(let i=0;i<3;i++){using x={value:i,[Symbol.dispose](){forStatementValues.push(this.value);}};}forStatementValues.push(8);})();assert.compareArray(forStatementValues,[0,1,2,8]);\nlet forInStatementValues=[];(function TestforInStatementValues(){for(let i in [0,1]){using x={value:i,[Symbol.dispose](){forInStatementValues.push(this.value);}};}forInStatementValues.push('Z');})();assert.compareArray(forInStatementValues,['0','1','Z']);\nlet forOfStatementValues=[];(function TestforOfStatementValues(){for(let i of [0,1]){using x={value:i,[Symbol.dispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(9);})();assert.compareArray(forOfStatementValues,[0,1,9]);\nlet functionBodyValues=[];(function TestfunctionBodyValues(){using x={value:7,[Symbol.dispose](){functionBodyValues.push(5);}};using y={value:2,[Symbol.dispose](){functionBodyValues.push(7);}};})();assert.compareArray(functionBodyValues,[7,5]);\nlet generatorBodyValues=[];function* gen(){using x={value:7,[Symbol.dispose](){generatorBodyValues.push(5);}};yield x;}(function TestgeneratorBodyValues(){let iter=gen();iter.next();iter.next();generatorBodyValues.push(8);})();assert.compareArray(generatorBodyValues,[5,8]);\nlet classStaticBlockBodyValues=[];class staticBlockClass{static{using x={value:7,[Symbol.dispose](){classStaticBlockBodyValues.push(5);}};}}(function TestclassStaticBlockBodyValues(){let example=new staticBlockClass();})();assert.compareArray(classStaticBlockBodyValues,[5]);\nlet derivedConstructorValues=[];class baseClass{constructor(){derivedConstructorValues.push(6);}}class subClass extends baseClass{constructor(){try{using x={value:7,[Symbol.dispose](){derivedConstructorValues.push(5);}};}catch(e){return;}finally{super();}}}(function TestderivedConstructorValues(){let example=new subClass();})();assert.compareArray(derivedConstructorValues,[5,6]);\nlet values=[];function TestInvalid(){{using x={value:8};values.push(3);}}assert.throws(TypeError,TestInvalid,'guard');"

elab "ermCombinedSynthetic%" : term => do
  let body := synthetic
  let .ok ts := ErmCombined.lex body | throwError "unsupported ErmCombined token"
  let some p := ErmCombined.parse ts | throwError "invalid ErmCombined test syntax"
  let some s := ErmCombined.samples ts p | throwError "no completing ErmCombined trajectory"
  return Lean.ShareCommon.shareCommon (Lean.toExpr s)

def proposal : Samples := ermCombinedSynthetic%

theorem lexed : lex synthetic = .ok proposal.tokens := by kernel_rfl
theorem parsed : parse proposal.tokens = some proposal.p := by kernel_rfl

theorem a : ErmCombined.block proposal.p.block ErmSync.realm = some proposal.a.world := by kernel_rfl
theorem b : ErmCombined.cycle proposal.p.counting proposal.a.world = some proposal.b.world := by kernel_rfl
theorem c : ErmCombined.cycle proposal.p.keys proposal.b.world = some proposal.c.world := by kernel_rfl
theorem d : ErmCombined.cycle proposal.p.elements proposal.c.world = some proposal.d.world := by kernel_rfl
theorem e : ErmCombined.body proposal.p.body proposal.d.world = some proposal.e.world := by kernel_rfl
theorem f : ErmCombined.generator proposal.p.generator proposal.e.world = some proposal.f.world := by kernel_rfl
theorem g : ErmCombined.staticBlock proposal.p.staticBody proposal.f.world = some proposal.g.world := by kernel_rfl
theorem i : ErmCombined.derivedBody proposal.p.base proposal.g.world = some proposal.i.world := by kernel_rfl
theorem t : ErmCombined.absent proposal.p.absent proposal.i.world = some proposal.t.world := by kernel_rfl
theorem evaluated : ErmCombined.approved proposal.p = true :=
  ErmCombined.checked proposal a b c d e f g i t
theorem accepted : inspect synthetic = some true := by
  unfold inspect
  rw [lexed]
  change (parse proposal.tokens).map approved = some true
  rw [parsed]
  exact congrArg some evaluated


end JsProof.Test262.ErmCombined.Tests

#print axioms JsProof.Test262.ErmCombined.lex
#print axioms JsProof.Test262.ErmCombined.frame
#print axioms JsProof.Test262.ErmCombined.Bound
#print axioms JsProof.Test262.ErmCombined.bound
#print axioms JsProof.Test262.ErmCombined.literal
#print axioms JsProof.Test262.ErmCombined.method
#print axioms JsProof.Test262.ErmCombined.selected
#print axioms JsProof.Test262.ErmCombined.invoke
#print axioms JsProof.Test262.ErmCombined.invoked
#print axioms JsProof.Test262.ErmCombined.step
#print axioms JsProof.Test262.ErmCombined.IterationStep
#print axioms JsProof.Test262.ErmCombined.iterated
#print axioms JsProof.Test262.ErmCombined.count
#print axioms JsProof.Test262.ErmCombined.counted
#print axioms JsProof.Test262.ErmCombined.update
#print axioms JsProof.Test262.ErmCombined.loop
#print axioms JsProof.Test262.ErmCombined.Counted
#print axioms JsProof.Test262.ErmCombined.progression
#print axioms JsProof.Test262.ErmCombined.input
#print axioms JsProof.Test262.ErmCombined.emit
#print axioms JsProof.Test262.ErmCombined.enumerate
#print axioms JsProof.Test262.ErmCombined.layout
#print axioms JsProof.Test262.ErmCombined.iterate
#print axioms JsProof.Test262.ErmCombined.traverse
#print axioms JsProof.Test262.ErmCombined.Traversed
#print axioms JsProof.Test262.ErmCombined.traversed
#print axioms JsProof.Test262.ErmCombined.Adjacent
#print axioms JsProof.Test262.ErmCombined.Pair
#print axioms JsProof.Test262.ErmCombined.Static
#print axioms JsProof.Test262.ErmCombined.Without
#print axioms JsProof.Test262.ErmCombined.Program
#print axioms JsProof.Test262.ErmCombined.release
#print axioms JsProof.Test262.ErmCombined.Released
#print axioms JsProof.Test262.ErmCombined.released
#print axioms JsProof.Test262.ErmCombined.start
#print axioms JsProof.Test262.ErmCombined.block
#print axioms JsProof.Test262.ErmCombined.Block
#print axioms JsProof.Test262.ErmCombined.blocked
#print axioms JsProof.Test262.ErmCombined.body
#print axioms JsProof.Test262.ErmCombined.Body
#print axioms JsProof.Test262.ErmCombined.called
#print axioms JsProof.Test262.ErmCombined.cycle
#print axioms JsProof.Test262.ErmCombined.Traversal
#print axioms JsProof.Test262.ErmCombined.cycled
#print axioms JsProof.Test262.ErmCombined.Iterator
#print axioms JsProof.Test262.ErmCombined.createGen
#print axioms JsProof.Test262.ErmCombined.Iterator.slots
#print axioms JsProof.Test262.ErmCombined.resume
#print axioms JsProof.Test262.ErmCombined.running
#print axioms JsProof.Test262.ErmCombined.saved
#print axioms JsProof.Test262.ErmCombined.once
#print axioms JsProof.Test262.ErmCombined.Paused
#print axioms JsProof.Test262.ErmCombined.pause
#print axioms JsProof.Test262.ErmCombined.Yielded
#print axioms JsProof.Test262.ErmCombined.yielded
#print axioms JsProof.Test262.ErmCombined.finish
#print axioms JsProof.Test262.ErmCombined.Finished
#print axioms JsProof.Test262.ErmCombined.finished
#print axioms JsProof.Test262.ErmCombined.generator
#print axioms JsProof.Test262.ErmCombined.Generated
#print axioms JsProof.Test262.ErmCombined.generated
#print axioms JsProof.Test262.ErmCombined.completed_not_reentered
#print axioms JsProof.Test262.ErmCombined.Class
#print axioms JsProof.Test262.ErmCombined.baseParent
#print axioms JsProof.Test262.ErmCombined.define
#print axioms JsProof.Test262.ErmCombined.heritage
#print axioms JsProof.Test262.ErmCombined.derive
#print axioms JsProof.Test262.ErmCombined.Derived
#print axioms JsProof.Test262.ErmCombined.derived
#print axioms JsProof.Test262.ErmCombined.allocation
#print axioms JsProof.Test262.ErmCombined.instanceOf
#print axioms JsProof.Test262.ErmCombined.Constructed
#print axioms JsProof.Test262.ErmCombined.constructed
#print axioms JsProof.Test262.ErmCombined.inner
#print axioms JsProof.Test262.ErmCombined.ReleasedInside
#print axioms JsProof.Test262.ErmCombined.inside
#print axioms JsProof.Test262.ErmCombined.staticBlock
#print axioms JsProof.Test262.ErmCombined.StaticDone
#print axioms JsProof.Test262.ErmCombined.static_first
#print axioms JsProof.Test262.ErmCombined.bind
#print axioms JsProof.Test262.ErmCombined.superCall
#print axioms JsProof.Test262.ErmCombined.BoundThis
#print axioms JsProof.Test262.ErmCombined.bound_this
#print axioms JsProof.Test262.ErmCombined.derivedBody
#print axioms JsProof.Test262.ErmCombined.DerivedDone
#print axioms JsProof.Test262.ErmCombined.base_after_close
#print axioms JsProof.Test262.ErmCombined.Without.literal
#print axioms JsProof.Test262.ErmCombined.absent
#print axioms JsProof.Test262.ErmCombined.Rejected
#print axioms JsProof.Test262.ErmCombined.rejected
#print axioms JsProof.Test262.ErmCombined.unreachable
#print axioms JsProof.Test262.ErmCombined.run
#print axioms JsProof.Test262.ErmCombined.Execution
#print axioms JsProof.Test262.ErmCombined.executed
#print axioms JsProof.Test262.ErmCombined.Runs
#print axioms JsProof.Test262.ErmCombined.approved
#print axioms JsProof.Test262.ErmCombined.approved_iff
#print axioms JsProof.Test262.ErmCombined.Decode.iife
#print axioms JsProof.Test262.ErmCombined.Decode.item
#print axioms JsProof.Test262.ErmCombined.Decode.block
#print axioms JsProof.Test262.ErmCombined.Decode.iteration
#print axioms JsProof.Test262.ErmCombined.Decode.cycle
#print axioms JsProof.Test262.ErmCombined.Decode.body
#print axioms JsProof.Test262.ErmCombined.Decode.request
#print axioms JsProof.Test262.ErmCombined.Decode.generator
#print axioms JsProof.Test262.ErmCombined.Decode.construct
#print axioms JsProof.Test262.ErmCombined.Decode.staticBlock
#print axioms JsProof.Test262.ErmCombined.Decode.constructorHead
#print axioms JsProof.Test262.ErmCombined.Decode.derived
#print axioms JsProof.Test262.ErmCombined.Decode.without
#print axioms JsProof.Test262.ErmCombined.Decode.program
#print axioms JsProof.Test262.ErmCombined.parse
#print axioms JsProof.Test262.ErmCombined.Image
#print axioms JsProof.Test262.ErmCombined.project
#print axioms JsProof.Test262.ErmCombined.Image.world
#print axioms JsProof.Test262.ErmCombined.Samples
#print axioms JsProof.Test262.ErmCombined.samples
#print axioms JsProof.Test262.ErmCombined.checked
#print axioms JsProof.Test262.ErmCombined.Pass
#print axioms JsProof.Test262.ErmCombined.verified
#print axioms JsProof.Test262.ErmCombined.Pass.replay
#print axioms JsProof.Test262.ErmCombined.Tests.lexed
#print axioms JsProof.Test262.ErmCombined.Tests.parsed
#print axioms JsProof.Test262.ErmCombined.Tests.a
#print axioms JsProof.Test262.ErmCombined.Tests.b
#print axioms JsProof.Test262.ErmCombined.Tests.c
#print axioms JsProof.Test262.ErmCombined.Tests.d
#print axioms JsProof.Test262.ErmCombined.Tests.e
#print axioms JsProof.Test262.ErmCombined.Tests.f
#print axioms JsProof.Test262.ErmCombined.Tests.g
#print axioms JsProof.Test262.ErmCombined.Tests.i
#print axioms JsProof.Test262.ErmCombined.Tests.t
#print axioms JsProof.Test262.ErmCombined.Tests.evaluated
#print axioms JsProof.Test262.ErmCombined.Tests.accepted
