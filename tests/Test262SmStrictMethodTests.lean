import Test262SmStrictMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictMethod.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect true "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = some true := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = some true := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"\");return [this.m,this];};var a=\"\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"\");" = some true := by kernel_rfl
example : inspect true "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"\\uD83D\\uDE03\");return [this.m,this];};var a=\"\\uD83D\\uDE03\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"\\uD83D\\uDE03\");" = some true := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"xyz\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = some false := by kernel_rfl
example : inspect true "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"wrong\");" = some false := by kernel_rfl
example : inspect true "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this,this.m];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = none := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use\\x20strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = none := by kernel_rfl
example : inspect true "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return\n[this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");" = none := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[0],\"abc\");" = none := by kernel_rfl
example : inspect false "var f=String.prototype.m=function(){\"use strict\";assert.sameValue(this,\"abc\");return [this.m,this];};var a=\"abc\".m();assert.sameValue(a[0],f);assert.sameValue(a[1],\"abc\");f();" = none := by kernel_rfl

end JsProof.Test262.SmStrictMethod.Tests

#print axioms JsProof.Test262.SmStrictMethod.lex
#print axioms JsProof.Test262.SmStrictMethod.Program
#print axioms JsProof.Test262.SmStrictMethod.parse
#print axioms JsProof.Test262.SmStrictMethod.string
#print axioms JsProof.Test262.SmStrictMethod.method
#print axioms JsProof.Test262.SmStrictMethod.stringProto
#print axioms JsProof.Test262.SmStrictMethod.write
#print axioms JsProof.Test262.SmStrictMethod.put
#print axioms JsProof.Test262.SmStrictMethod.installed
#print axioms JsProof.Test262.SmStrictMethod.valid
#print axioms JsProof.Test262.SmStrictMethod.lookup
#print axioms JsProof.Test262.SmStrictMethod.Lookup
#print axioms JsProof.Test262.SmStrictMethod.looked
#print axioms JsProof.Test262.SmStrictMethod.factory
#print axioms JsProof.Test262.SmStrictMethod.distinct
#print axioms JsProof.Test262.SmStrictMethod.pair
#print axioms JsProof.Test262.SmStrictMethod.finishArray
#print axioms JsProof.Test262.SmStrictMethod.done
#print axioms JsProof.Test262.SmStrictMethod.atSlot
#print axioms JsProof.Test262.SmStrictMethod.checked
#print axioms JsProof.Test262.SmStrictMethod.Returned
#print axioms JsProof.Test262.SmStrictMethod.returned
#print axioms JsProof.Test262.SmStrictMethod.sent
#print axioms JsProof.Test262.SmStrictMethod.start
#print axioms JsProof.Test262.SmStrictMethod.perform
#print axioms JsProof.Test262.SmStrictMethod.Executes
#print axioms JsProof.Test262.SmStrictMethod.executed
#print axioms JsProof.Test262.SmStrictMethod.Executes.no_writeback
#print axioms JsProof.Test262.SmStrictMethod.approved
#print axioms JsProof.Test262.SmStrictMethod.Runs
#print axioms JsProof.Test262.SmStrictMethod.approved_iff
#print axioms JsProof.Test262.SmStrictMethod.Pass
#print axioms JsProof.Test262.SmStrictMethod.verified
#print axioms JsProof.Test262.SmStrictMethod.both
#print axioms JsProof.Test262.SmStrictMethod.Pass.replay
