import Test262SmTargetArgs
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetArgs.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : Objects.Arguments.Selection.linked false 0 ["x"] 0 = false := by kernel_rfl
example : Objects.Arguments.Selection.linked false 3 ["x"] 0 = true := by kernel_rfl
example : Objects.Arguments.Selection.linked false 3 ["x"] 3 = false := by kernel_rfl
example : Objects.Arguments.Selection.linked true 3 ["x"] 0 = false := by kernel_rfl
example : (after [GeneratorMeta.num 2] (GeneratorMeta.num 7)).node 1 =
    some (updated [GeneratorMeta.num 2] (GeneratorMeta.num 7)) := by kernel_rfl

example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[];for(let q=0;q<3;q++)new F();" = some true := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[];for(let q=0;q<3;q++)new F(...[]);" = some true := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = some true := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,0]);" = some false := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8]);" = some false := by kernel_rfl
example : inspect "var a;function F(arguments){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(a){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let x=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[0]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length+1]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,x);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(.. .[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<0;q++)new F(...[8,9]);" = none := by kernel_rfl
example : inspect "var a;function F(x){assert.sameValue(arguments.length,a.length);for(let j=0;j<arguments.length;j++)assert.sameValue(arguments[j],a[j]);let t=new.target;arguments[arguments.length]=17;assert.sameValue(new.target,t);}a=[8,9];for(let q=0;q<3;q++)new F(...[8,9]);a=[];" = none := by kernel_rfl

end JsProof.Test262.SmTargetArgs.Tests

#print axioms JsProof.Test262.SmTargetArgs.lex
#print axioms JsProof.Test262.SmTargetArgs.Row
#print axioms JsProof.Test262.SmTargetArgs.Program
#print axioms JsProof.Test262.SmTargetArgs.argumentsLength
#print axioms JsProof.Test262.SmTargetArgs.definition
#print axioms JsProof.Test262.SmTargetArgs.entries
#print axioms JsProof.Test262.SmTargetArgs.row
#print axioms JsProof.Test262.SmTargetArgs.rows
#print axioms JsProof.Test262.SmTargetArgs.parse
#print axioms JsProof.Test262.SmTargetArgs.image
#print axioms JsProof.Test262.SmTargetArgs.before
#print axioms JsProof.Test262.SmTargetArgs.updated
#print axioms JsProof.Test262.SmTargetArgs.after
#print axioms JsProof.Test262.SmTargetArgs.firstMissing
#print axioms JsProof.Test262.SmTargetArgs.Written
#print axioms JsProof.Test262.SmTargetArgs.write
#print axioms JsProof.Test262.SmTargetArgs.Context
#print axioms JsProof.Test262.SmTargetArgs.run
#print axioms JsProof.Test262.SmTargetArgs.Saved
#print axioms JsProof.Test262.SmTargetArgs.save
#print axioms JsProof.Test262.SmTargetArgs.lengthRead
#print axioms JsProof.Test262.SmTargetArgs.matched
#print axioms JsProof.Test262.SmTargetArgs.inside
#print axioms JsProof.Test262.SmTargetArgs.match_index
#print axioms JsProof.Test262.SmTargetArgs.Compared
#print axioms JsProof.Test262.SmTargetArgs.Compared.inputs
#print axioms JsProof.Test262.SmTargetArgs.compare_iff
#print axioms JsProof.Test262.SmTargetArgs.Row.values
#print axioms JsProof.Test262.SmTargetArgs.Row.expected
#print axioms JsProof.Test262.SmTargetArgs.Row.supplied
#print axioms JsProof.Test262.SmTargetArgs.supplied_iff
#print axioms JsProof.Test262.SmTargetArgs.Row.accept
#print axioms JsProof.Test262.SmTargetArgs.Visit
#print axioms JsProof.Test262.SmTargetArgs.Visit.assertion
#print axioms JsProof.Test262.SmTargetArgs.Trace
#print axioms JsProof.Test262.SmTargetArgs.trace_iff
#print axioms JsProof.Test262.SmTargetArgs.Trace.count
#print axioms JsProof.Test262.SmTargetArgs.batch
#print axioms JsProof.Test262.SmTargetArgs.Batch
#print axioms JsProof.Test262.SmTargetArgs.batch_iff
#print axioms JsProof.Test262.SmTargetArgs.allocations
#print axioms JsProof.Test262.SmTargetArgs.Batch.count
#print axioms JsProof.Test262.SmTargetArgs.Batch.last
#print axioms JsProof.Test262.SmTargetArgs.approved
#print axioms JsProof.Test262.SmTargetArgs.Runs
#print axioms JsProof.Test262.SmTargetArgs.approved_iff
#print axioms JsProof.Test262.SmTargetArgs.Pass
#print axioms JsProof.Test262.SmTargetArgs.verified
#print axioms JsProof.Test262.SmTargetArgs.Pass.replay
