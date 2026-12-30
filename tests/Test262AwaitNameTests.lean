import Test262AwaitName
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AwaitName.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example (s e : Bool) : ¬ Allows s true false .binding e :=
  fun h => nomatch h.2.1
example (s e : Bool) : ¬ Allows s false true .reference e :=
  fun h => nomatch h.2.2
example (s e : Bool) : Allows s false false .binding e :=
  (allows_iff ..).mpr ⟨rfl,rfl⟩

example : inspect "var await=37;assert.sameValue(aw\\u0061it,37);" = some true := by kernel_rfl
example : inspect "var \\u{61}wait=13;assert.sameValue(await,1);" = some false := by kernel_rfl
example : inspect "async /*xx*/ function \\u0061wait(){return 91}assert(await instanceof Function);" = some true := by kernel_rfl
example : inspect "as\\u0079nc function await(){return 91}assert(await instanceof Function);" = none := by kernel_rfl
example : inspect "async /*\n*/ function await(){return 91}assert(await instanceof Function);" = none := by kernel_rfl
example : inspect "async function await(){return\n91}assert(await instanceof Function);" = none := by kernel_rfl
example : inspect "async function await(){return 91}assert(await instanceof Object);" = none := by kernel_rfl
example : inspect "class \\u{61}w\\u0061it{/*body*/}" = some true := by kernel_rfl
example : inspect "var C=class /*class*/await{};" = some true := by kernel_rfl
example : inspect "class aw\\u0061itz{}" = none := by kernel_rfl
example : inspect "class #await{}" = none := by kernel_rfl
example : inspect "class aw\\u00x1it{}" = none := by kernel_rfl
example : inspect "class awa\\u{69}t{};throw 0;" = none := by kernel_rfl
example : inspect "cl\\u0061ss await{}" = none := by kernel_rfl
example : inspect "class aw\\u0061it{static{await;}}" = none := by kernel_rfl
example : inspect "var C = class await {}; C = 2;" = none := by kernel_rfl
example : inspect "var await=13;assert.sameValue(await,13);var await;" = none := by kernel_rfl
example : inspect "var await=2;assert.sameValue(await,2000000000);" = none := by kernel_rfl

end JsProof.Test262.AwaitName.Tests

#print axioms JsProof.Test262.AwaitName.extra
#print axioms JsProof.Test262.AwaitName.scan
#print axioms JsProof.Test262.AwaitName.lex
#print axioms JsProof.Test262.AwaitName.Scanned
#print axioms JsProof.Test262.AwaitName.scan_sound
#print axioms JsProof.Test262.AwaitName.scanned
#print axioms JsProof.Test262.AwaitName.Allows
#print axioms JsProof.Test262.AwaitName.allows_iff
#print axioms JsProof.Test262.AwaitName.spelling
#print axioms JsProof.Test262.AwaitName.Form
#print axioms JsProof.Test262.AwaitName.Program
#print axioms JsProof.Test262.AwaitName.name
#print axioms JsProof.Test262.AwaitName.small
#print axioms JsProof.Test262.AwaitName.parse
#print axioms JsProof.Test262.AwaitName.k
#print axioms JsProof.Test262.AwaitName.c
#print axioms JsProof.Test262.AwaitName.begin
#print axioms JsProof.Test262.AwaitName.write
#print axioms JsProof.Test262.AwaitName.Variable
#print axioms JsProof.Test262.AwaitName.initialized
#print axioms JsProof.Test262.AwaitName.asyncParent
#print axioms JsProof.Test262.AwaitName.allocated
#print axioms JsProof.Test262.AwaitName.world
#print axioms JsProof.Test262.AwaitName.AsyncBound
#print axioms JsProof.Test262.AwaitName.asynchronous
#print axioms JsProof.Test262.AwaitName.inner
#print axioms JsProof.Test262.AwaitName.Captured
#print axioms JsProof.Test262.AwaitName.captured
#print axioms JsProof.Test262.AwaitName.Shape
#print axioms JsProof.Test262.AwaitName.named
#print axioms JsProof.Test262.AwaitName.Declaration
#print axioms JsProof.Test262.AwaitName.declared
#print axioms JsProof.Test262.AwaitName.startExpr
#print axioms JsProof.Test262.AwaitName.builtExpr
#print axioms JsProof.Test262.AwaitName.globalExpr
#print axioms JsProof.Test262.AwaitName.finalExpr
#print axioms JsProof.Test262.AwaitName.Expression
#print axioms JsProof.Test262.AwaitName.expression
#print axioms JsProof.Test262.AwaitName.Form.probe
#print axioms JsProof.Test262.AwaitName.accepted
#print axioms JsProof.Test262.AwaitName.approved
#print axioms JsProof.Test262.AwaitName.Admitted
#print axioms JsProof.Test262.AwaitName.Checked
#print axioms JsProof.Test262.AwaitName.checked
#print axioms JsProof.Test262.AwaitName.Finished
#print axioms JsProof.Test262.AwaitName.finish
#print axioms JsProof.Test262.AwaitName.Observed
#print axioms JsProof.Test262.AwaitName.evaluated
#print axioms JsProof.Test262.AwaitName.Pass
#print axioms JsProof.Test262.AwaitName.verified
#print axioms JsProof.Test262.AwaitName.Pass.replay
