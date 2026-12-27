import Test262OperatorTables
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable.Boundary

theorem noSamples : probe r#"var a=[];var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = some false := by kernel_rfl

theorem gap : probe r#"var a=[];a[1]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = some false := by kernel_rfl

theorem rounding : probe r#"var a=[];a[0]=4;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = some false := by kernel_rfl

theorem overlap : probe r#"var a=[];a[0]=0;var b=2;var i=0;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = some false := by kernel_rfl

theorem legacy : probe r#"var a=[];a[0]=0;var b=02;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem badIndex : probe r#"var a=[];a[00]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem otherUpdate : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;j++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem postfixBreak : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;i
++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem badCondition : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<=a.length;i++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem badAsi : probe r#"var a=[];a[0]=0 var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = none := by kernel_rfl

theorem mixedTarget : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[b]**b,0);}"# = some false := by kernel_rfl

theorem illegalThrow : probe r#"var a=[];a[0]=+Infinity;var b=-7;for(var k=0;k<a.length;k++){if(Math.pow(a[k],b)!==+0){throw
new Test262Error("bad "+a[k]);}}"# = none := by kernel_rfl

theorem earlyError : probe r#"var a=[];a[0]=+Infinity;var b=-7;for(var k=0;k<a.length;k++){if(Math.pow(a[k],b)!==+0){throw new Test262Error("bad "+);}}"# = none := by kernel_rfl

theorem ignoredWrite : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);b=77;}"# = none := by kernel_rfl

theorem lexicalShadow : probe r#"var Math=1;var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}"# = some false := by kernel_rfl

theorem trailing : probe r#"var a=[];a[0]=0;var b=2;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**b,0);}false;"# = none := by kernel_rfl

theorem fractionalLimit : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=1.25;var b=2;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some false := by kernel_rfl

theorem wrongType : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=2;var b=2;for(var i=0;i<a;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some false := by kernel_rfl

theorem missingLiteral : probe r#"var a=new Array();a[0]=-0;a[1]=-Infinity;var n=1;var b=3;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),-0,"["+a[i]+":"+b+);}"# = none := by kernel_rfl

theorem emptyBody : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=0;var b=2;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some false := by kernel_rfl

theorem scalarArray : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=2;var b=2;for(var i=0;i<n.length;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some false := by kernel_rfl

end JsProof.Test262.OperatorTable.Boundary

#print axioms JsProof.Test262.OperatorTable.Boundary.fractionalLimit
#print axioms JsProof.Test262.OperatorTable.Boundary.wrongType
#print axioms JsProof.Test262.OperatorTable.Boundary.missingLiteral
#print axioms JsProof.Test262.OperatorTable.Boundary.emptyBody
#print axioms JsProof.Test262.OperatorTable.Boundary.scalarArray

#print axioms JsProof.Test262.OperatorTable.Boundary.noSamples
#print axioms JsProof.Test262.OperatorTable.Boundary.gap
#print axioms JsProof.Test262.OperatorTable.Boundary.rounding
#print axioms JsProof.Test262.OperatorTable.Boundary.overlap
#print axioms JsProof.Test262.OperatorTable.Boundary.legacy
#print axioms JsProof.Test262.OperatorTable.Boundary.badIndex
#print axioms JsProof.Test262.OperatorTable.Boundary.otherUpdate
#print axioms JsProof.Test262.OperatorTable.Boundary.postfixBreak
#print axioms JsProof.Test262.OperatorTable.Boundary.badCondition
#print axioms JsProof.Test262.OperatorTable.Boundary.badAsi
#print axioms JsProof.Test262.OperatorTable.Boundary.mixedTarget
#print axioms JsProof.Test262.OperatorTable.Boundary.illegalThrow
#print axioms JsProof.Test262.OperatorTable.Boundary.earlyError
#print axioms JsProof.Test262.OperatorTable.Boundary.ignoredWrite
#print axioms JsProof.Test262.OperatorTable.Boundary.lexicalShadow
#print axioms JsProof.Test262.OperatorTable.Boundary.trailing
