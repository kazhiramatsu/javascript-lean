import Test262MathAngle
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathAngle.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : MathExact.angle .negZero .posZero = some .negZero := by kernel_rfl
example : MathExact.angle .posZero .negZero = none := by kernel_rfl
example : MathExact.angle .negInfinity .posInfinity = none := by kernel_rfl
example : MathExact.angle (.ofInt (-8)) .posInfinity = some .negZero := by kernel_rfl
example : MathExact.angle (.ofNat 8) .posInfinity = some .posZero := by kernel_rfl

example : inspect "var x=Infinity;var y=new Array();y[0]=-1;y[1]=-1.7976931348623157E308;y[2]=-2;var ynum=3;for(var i=0;i<ynum;i++){assert.sameValue(Math.atan2(y[i],x),-0,\"(\"+y[i]+\", Infinity)\");}" = some true := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),-0,x[i]);}" = some true := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),+0,x[i]);}" = some false := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=-1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),-0,x[i]);}" = some false := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[1]=4;x[1]=1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),-0,x[i]);}" = none := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(x[i],y),-0,x[i]);}" = none := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=1;var xnum=2;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),-0,x[i]);}" = none := by kernel_rfl
example : inspect "var y=-0;var x=new Array();x[0]=3;x[2]=4;x[1]=1;var xnum=3;for(var i=0;i<xnum;i++){assert.sameValue(Math.atan2(y,x[i]),-0,x[i]);}x[3]=9;" = none := by kernel_rfl

end JsProof.Test262.MathAngle.Tests

#print axioms JsProof.Test262.MathAngle.sign
#print axioms JsProof.Test262.MathAngle.limit
#print axioms JsProof.Test262.MathAngle.horizontal
#print axioms JsProof.Test262.MathAngle.Evaluated
#print axioms JsProof.Test262.MathAngle.evaluated_iff
#print axioms JsProof.Test262.MathAngle.zero_sign
#print axioms JsProof.Test262.MathAngle.field
#print axioms JsProof.Test262.MathAngle.hole
#print axioms JsProof.Test262.MathAngle.full
#print axioms JsProof.Test262.MathAngle.store
#print axioms JsProof.Test262.MathAngle.Skipped
#print axioms JsProof.Test262.MathAngle.Built
#print axioms JsProof.Test262.MathAngle.skipped
#print axioms JsProof.Test262.MathAngle.built
#print axioms JsProof.Test262.MathAngle.inert
#print axioms JsProof.Test262.MathAngle.world
#print axioms JsProof.Test262.MathAngle.Read
#print axioms JsProof.Test262.MathAngle.Walk
#print axioms JsProof.Test262.MathAngle.indexed
#print axioms JsProof.Test262.MathAngle.Walk.deterministic
#print axioms JsProof.Test262.MathAngle.Program
#print axioms JsProof.Test262.MathAngle.Program.x
#print axioms JsProof.Test262.MathAngle.Program.y
#print axioms JsProof.Test262.MathAngle.Program.contents
#print axioms JsProof.Test262.MathAngle.valid
#print axioms JsProof.Test262.MathAngle.Check
#print axioms JsProof.Test262.MathAngle.valid_iff
#print axioms JsProof.Test262.MathAngle.approved
#print axioms JsProof.Test262.MathAngle.Runs
#print axioms JsProof.Test262.MathAngle.approved_iff
#print axioms JsProof.Test262.MathAngle.Runs.all
#print axioms JsProof.Test262.MathAngle.Tokens
#print axioms JsProof.Test262.MathAngle.lex
#print axioms JsProof.Test262.MathAngle.Read.ascii
#print axioms JsProof.Test262.MathAngle.Read.indexed
#print axioms JsProof.Test262.MathAngle.Read.define
#print axioms JsProof.Test262.MathAngle.Read.loop
#print axioms JsProof.Test262.MathAngle.Read.note
#print axioms JsProof.Test262.MathAngle.Read.core
#print axioms JsProof.Test262.MathAngle.parse
#print axioms JsProof.Test262.MathAngle.Pass
#print axioms JsProof.Test262.MathAngle.verified
#print axioms JsProof.Test262.MathAngle.Pass.replay
#print axioms JsProof.Test262.MathAngle.Pass.answers
