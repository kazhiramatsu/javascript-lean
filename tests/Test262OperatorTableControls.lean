import Test262OperatorTables
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OperatorTable.Controls

theorem odd : probe r#"var x=[];x[0]=-0;var y=3;for(var u=0;u<x.length;u++){assert.sameValue(x[u]**y,-0,x[u]+" raised to "+y);}"# = some true := by kernel_rfl

theorem product : probe r#"var e=[];e[1]=-Math.E;e[0]=1.5;var xs=[];xs[0]=-2
xs[1]=-Math.PI;for(var i=0;i<xs.length;i++){for(var j=0;j<e.length;j++){assert.sameValue(xs[i]**e[j],NaN,xs[i]+" ^ "+e[j]);}}"# = some true := by kernel_rfl

theorem pow : probe r#"var a=[];a[0]=+Infinity;var b=-7;for(var k=0;k<a.length;k++){if(Math.pow(a[k],b)!==+0){throw new Test262Error("bad "+a[k]);}}"# = some true := by kernel_rfl

theorem wrongSign : probe r#"var x=[];x[0]=-0;var y=3;for(var u=0;u<x.length;u++){assert.sameValue(x[u]**y,0,x[u]+" raised to "+y);}"# = some false := by kernel_rfl

theorem wrongGuard : probe r#"var a=[];a[0]=+Infinity;var b=-7;for(var k=0;k<a.length;k++){if(Math.pow(a[k],b)!==+Infinity){throw new Test262Error("bad "+a[k]);}}"# = some false := by kernel_rfl

theorem lastIndex : probe r#"var a=[];a[1]=Infinity;a[0]=-Infinity;var y=-3;for(var i=0;i<a.length;i++){assert.sameValue(a[i]**y,-0);}"# = some false := by kernel_rfl

theorem innerLast : probe r#"var x=[];var y=[];x[0]=Infinity;x[1]=-Infinity;y[0]=2;y[1]=3;for(var i=0;i<x.length;i++){for(var j=0;j<y.length;j++){assert.sameValue(x[i]**y[j],Infinity);}}"# = some false := by kernel_rfl

theorem overwritten : probe r#"var xs=[];xs[0]=NaN;xs[0]=-0;var y=-3;for(var i=0;i<xs.length;i++){assert.sameValue(xs[i]**y,-Infinity,"old value must be ignored");}"# = some true := by kernel_rfl

theorem signedZeroEqual : probe r#"var xs=[];xs[0]=-Infinity;var y=-3;for(var k=0;k<xs.length;k++){if((xs[k]**y)!==0){throw new Test262Error("bad value");}}"# = some true := by kernel_rfl

theorem zeroExponent : probe r#"var t=[];t[0]=NaN;t[1]=Math.E;var y=-0;for(var i=0;i<t.length;i++){assert.sameValue(t[i]**y,1);}"# = some true := by kernel_rfl

theorem negativeOdd : probe r#"var t=[];t[0]=-5;t[1]=-9;var x=-Infinity;for(var j=0;j<t.length;j++){assert.sameValue(x**t[j],-0);}"# = some true := by kernel_rfl

theorem nanGuard : probe r#"var t=[];t[0]=NaN;var y=1;for(var i=0;i<t.length;i++){if(t[i]**y!==NaN){throw new Test262Error("NaN !== NaN");}}"# = some false := by kernel_rfl

theorem scalarLimit : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=2;var b=2;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some true := by kernel_rfl

theorem narrow : probe r#"var a=new Array();a[0]=-0;a[1]=-Infinity;var n=1;var b=3;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),-0,"["+a[i]+":"+b+"]");}"# = some true := by kernel_rfl

theorem widen : probe r#"var a=new Array();a[0]=-0;a[1]=-Infinity;var n=2;var b=3;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),-0,"["+a[i]+":"+b+"]");}"# = some false := by kernel_rfl

theorem overlapZero : probe r#"var a=new Array();a[0]=-0;a[1]=0;var n=2;var b=3;for(var i=0;i<n;i++){assert.sameValue(Math.pow(a[i],b),+0,a[i]);}"# = some false := by kernel_rfl

end JsProof.Test262.OperatorTable.Controls

#print axioms JsProof.Test262.OperatorTable.Controls.scalarLimit
#print axioms JsProof.Test262.OperatorTable.Controls.narrow
#print axioms JsProof.Test262.OperatorTable.Controls.widen
#print axioms JsProof.Test262.OperatorTable.Controls.overlapZero

#print axioms JsProof.Test262.OperatorTable.Controls.odd
#print axioms JsProof.Test262.OperatorTable.Controls.product
#print axioms JsProof.Test262.OperatorTable.Controls.pow
#print axioms JsProof.Test262.OperatorTable.Controls.wrongSign
#print axioms JsProof.Test262.OperatorTable.Controls.wrongGuard
#print axioms JsProof.Test262.OperatorTable.Controls.lastIndex
#print axioms JsProof.Test262.OperatorTable.Controls.innerLast
#print axioms JsProof.Test262.OperatorTable.Controls.overwritten
#print axioms JsProof.Test262.OperatorTable.Controls.signedZeroEqual
#print axioms JsProof.Test262.OperatorTable.Controls.zeroExponent
#print axioms JsProof.Test262.OperatorTable.Controls.negativeOdd
#print axioms JsProof.Test262.OperatorTable.Controls.nanGuard
