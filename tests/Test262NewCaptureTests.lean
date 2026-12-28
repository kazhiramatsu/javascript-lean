import Test262NewCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NewCapture.Tests

def test (foreign : Bool) (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check foreign p

def ctor := "var x=function(){this.foo=9;};var result=new x(x=4);"
def assertions := "assert.sameValue(x,4);assert.sameValue(result.foo,9);"
def realmCase := "var otherParseInt=$262.createRealm().global.parseInt;assert.sameValue(typeof otherParseInt,'function');assert.throws(TypeError,function(){new otherParseInt(5);});assert.throws(TypeError,function(){new otherParseInt;});"
theorem global : test false (ctor ++ assertions) = true := by kernel_rfl
theorem foreign : test true realmCase = true := by kernel_rfl
theorem savedRef : check false (.primitive 17 8 17 8) = true := by kernel_rfl

theorem regular : test false realmCase = false := by kernel_rfl
theorem noHost : test true (ctor ++ assertions) = false := by kernel_rfl
theorem wrapped : test false ("function fn(){" ++ ctor ++ assertions ++ "}fn();") = true :=
  by kernel_rfl
theorem missing : test false ("function fn(){" ++ ctor ++ assertions ++ "}") = false :=
  by kernel_rfl
theorem swapped : check false (.saved false 9 4 9 4) = false := by kernel_rfl
theorem postArg : check false (.primitive 1 2 1 1) = false := by kernel_rfl
theorem wrongScope : test false ("var x={};assert.throws(TypeError,function(){new x(x=Object);});assert.sameValue(x,Array);") = false :=
  by kernel_rfl
theorem noSuffix : test true (realmCase ++ "new otherParseInt();") = false := by kernel_rfl

end JsProof.Test262.NewCapture.Tests

#print axioms JsProof.Test262.NewCapture.V
#print axioms JsProof.Test262.NewCapture.Tokens
#print axioms JsProof.Test262.NewCapture.lex
#print axioms JsProof.Test262.NewCapture.Program
#print axioms JsProof.Test262.NewCapture.Program.foreign
#print axioms JsProof.Test262.NewCapture.Read.raises
#print axioms JsProof.Test262.NewCapture.Read.saved
#print axioms JsProof.Test262.NewCapture.Read.objectCase
#print axioms JsProof.Test262.NewCapture.Read.primitive
#print axioms JsProof.Test262.NewCapture.Read.other
#print axioms JsProof.Test262.NewCapture.parse
#print axioms JsProof.Test262.NewCapture.build
#print axioms JsProof.Test262.NewCapture.enabled
#print axioms JsProof.Test262.NewCapture.ops
#print axioms JsProof.Test262.NewCapture.readsX
#print axioms JsProof.Test262.NewCapture.assign
#print axioms JsProof.Test262.NewCapture.capture
#print axioms JsProof.Test262.NewCapture.savedCall
#print axioms JsProof.Test262.NewCapture.postArgument
#print axioms JsProof.Test262.NewCapture.old
#print axioms JsProof.Test262.NewCapture.before
#print axioms JsProof.Test262.NewCapture.constructed
#print axioms JsProof.Test262.NewCapture.changedToArray
#print axioms JsProof.Test262.NewCapture.replace
#print axioms JsProof.Test262.NewCapture.two
#print axioms JsProof.Test262.NewCapture.afterTwo
#print axioms JsProof.Test262.NewCapture.both
#print axioms JsProof.Test262.NewCapture.changedToFunction
#print axioms JsProof.Test262.NewCapture.Foreign.remote
#print axioms JsProof.Test262.NewCapture.Foreign.functionBase
#print axioms JsProof.Test262.NewCapture.Foreign.parseIntId
#print axioms JsProof.Test262.NewCapture.Foreign.errorCtor
#print axioms JsProof.Test262.NewCapture.Foreign.errorBase
#print axioms JsProof.Test262.NewCapture.Foreign.global
#print axioms JsProof.Test262.NewCapture.Foreign.realm
#print axioms JsProof.Test262.NewCapture.Foreign.host
#print axioms JsProof.Test262.NewCapture.Foreign.callable
#print axioms JsProof.Test262.NewCapture.Foreign.obtainFn
#print axioms JsProof.Test262.NewCapture.Foreign.readFn
#print axioms JsProof.Test262.NewCapture.Foreign.located
#print axioms JsProof.Test262.NewCapture.Foreign.check
#print axioms JsProof.Test262.NewCapture.Foreign.localError
#print axioms JsProof.Test262.NewCapture.Foreign.withArgs
#print axioms JsProof.Test262.NewCapture.Foreign.run
#print axioms JsProof.Test262.NewCapture.Foreign.distinct
#print axioms JsProof.Test262.NewCapture.Result
#print axioms JsProof.Test262.NewCapture.enter
#print axioms JsProof.Test262.NewCapture.leave
#print axioms JsProof.Test262.NewCapture.saved
#print axioms JsProof.Test262.NewCapture.lookupXIsObject
#print axioms JsProof.Test262.NewCapture.localScope
#print axioms JsProof.Test262.NewCapture.rejectedObject
#print axioms JsProof.Test262.NewCapture.rejectedPrimitive
#print axioms JsProof.Test262.NewCapture.execute
#print axioms JsProof.Test262.NewCapture.Runs
#print axioms JsProof.Test262.NewCapture.succeeds
#print axioms JsProof.Test262.NewCapture.succeeds_iff
#print axioms JsProof.Test262.NewCapture.invalidObject
#print axioms JsProof.Test262.NewCapture.invalidPrimitive
#print axioms JsProof.Test262.NewCapture.check
#print axioms JsProof.Test262.NewCapture.Effects
#print axioms JsProof.Test262.NewCapture.check_iff
#print axioms JsProof.Test262.NewCapture.Pass
#print axioms JsProof.Test262.NewCapture.pass_both
#print axioms JsProof.Test262.NewCapture.replay
#print axioms JsProof.Test262.NewCapture.closed
#print axioms JsProof.Test262.NewCapture.foreignOnly
#print axioms JsProof.Test262.NewCapture.Tests.global
#print axioms JsProof.Test262.NewCapture.Tests.foreign
#print axioms JsProof.Test262.NewCapture.Tests.savedRef
#print axioms JsProof.Test262.NewCapture.Tests.regular
#print axioms JsProof.Test262.NewCapture.Tests.noHost
#print axioms JsProof.Test262.NewCapture.Tests.wrapped
#print axioms JsProof.Test262.NewCapture.Tests.missing
#print axioms JsProof.Test262.NewCapture.Tests.swapped
#print axioms JsProof.Test262.NewCapture.Tests.postArg
#print axioms JsProof.Test262.NewCapture.Tests.wrongScope
#print axioms JsProof.Test262.NewCapture.Tests.noSuffix
