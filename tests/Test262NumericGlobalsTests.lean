import Test262NumericGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericGlobals.Tests

open JsProof.Values JsProof.Objects



def check (s : String) : Option Bool :=
  ((lex s).toOption.bind parse).map approved

def symbolCase := "var s=Symbol(1);assert.throws(TypeError,function(){isNaN(s);});"
def inheritedCase := "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){isNaN(obj1);});assert.throws(Test262Error,function(){isNaN(obj2);});"
def getterCase := "var obj=Object.defineProperty({},Symbol.toPrimitive,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){isFinite(obj);});"
def abruptCase := "var obj={};obj[Symbol.toPrimitive]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){isFinite(obj);});"
def invalidCase := "var obj={};obj[Symbol.toPrimitive]=true;assert.throws(TypeError,function(){isFinite(obj);},\"invalid\");obj[Symbol.toPrimitive]={};assert.throws(TypeError,function(){isFinite(obj);},\"invalid\");obj[Symbol.toPrimitive]=42;assert.throws(TypeError,function(){isFinite(obj);},\"invalid\");obj[Symbol.toPrimitive]=Symbol.toPrimitive;assert.throws(TypeError,function(){isFinite(obj);},\"invalid\");obj[Symbol.toPrimitive]=\"\";assert.throws(TypeError,function(){isFinite(obj);},\"invalid\");"
def badResultCase := "var obj={};obj[Symbol.toPrimitive]=function(){return [42];};assert.throws(TypeError,function(){isNaN(obj);});"
def symbolResultCase := "var obj={};obj[Symbol.toPrimitive]=function(){return Symbol.toPrimitive;};assert.throws(TypeError,function(){isNaN(obj);});"
def observedCase := "var called=0;var obj={valueOf:function(){called=NaN;return Infinity;},toString:function(){called=NaN;return Infinity;}};obj[Symbol.toPrimitive]=function(){called+=1;return \"1e\";};assert.sameValue(isNaN(obj),true,\"converted\");assert.sameValue(called,1);called=0;obj[Symbol.toPrimitive]=function(){called+=1;return false;};assert.sameValue(isNaN(obj),false,\"converted\");assert.sameValue(called,1);called=0;obj[Symbol.toPrimitive]=function(){called+=1;return -Infinity;};assert.sameValue(isNaN(obj),false,\"converted\");assert.sameValue(called,1);"
example : check symbolCase = some true := by kernel_rfl
theorem inheritedRun : check inheritedCase = some true := by kernel_rfl
example : check getterCase = some true := by kernel_rfl
example : check abruptCase = some true := by kernel_rfl
example : check invalidCase = some true := by kernel_rfl
example : check badResultCase = some true := by kernel_rfl
example : check symbolResultCase = some true := by kernel_rfl
theorem observedRun : check observedCase = some true := by kernel_rfl

#guard check (symbolCase.replace "TypeError" "Test262Error") != some true
#guard check (getterCase.replace "get:" "value:") != some true
#guard check (getterCase.replace "throw new" "throw/**/\nnew") != some true
#guard check (abruptCase.replace "throw new" "throw\nnew") != some true
#guard check (abruptCase.replace "isFinite(obj)" "isFinite(0)") != some true
#guard check (inheritedCase.replace "isNaN(obj1)" "isNaN(obj2)") != some true
#guard check (inheritedCase.replace "toString" "valueOf") != some true
#guard check (inheritedCase.replace "isNaN(obj2)" "isFinite(obj2)") != some true
#guard check (invalidCase.replace "Symbol.toPrimitive" "Symbol.iterator") != some true
#guard check (invalidCase.replace "42" "null") != some true
#guard check (invalidCase.replace "42" "undefined") != some true
#guard check (invalidCase.replace "true" "false") != some true
#guard check (badResultCase.replace "return [" "return\n[") != some true
#guard check (badResultCase.replace "42" "{x:1}") != some true
#guard check (symbolResultCase.replace "return Symbol" "return/*\n*/Symbol") != some true
#guard check (observedCase.replace "called+=1" "called+=2") != some true
#guard check (observedCase.replace ";called=0;" ";") != some true
#guard check (observedCase.replace "isNaN(obj),true" "isNaN(obj),false") != some true
#guard check (observedCase.replace "called,1" "called,0") != some true
#guard check (observedCase.replace "\"1e\"" "\"1\"") != some true
#guard check (observedCase ++ "eval('');") == none
#guard check ("var isNaN; " ++ symbolCase) == none
#guard check "var obj={};" == none

example : run ops .finite (realm {}) [.primitive (.big 3)] =
    some (.typeError,realm {}) := by kernel_rfl
example : run ops .nan (realm {}) [] = some (.normal true,realm {}) := by kernel_rfl
example : run ops .nan (realm {}) [.primitive (.text [48]), .symbol 0] =
    some (.normal false,realm {}) := by kernel_rfl
example : run ops .finite (realm {}) [.primitive (.text [48]), .symbol 0] =
    some (.normal true,realm {}) := by kernel_rfl
example : check "var called=0;var obj={valueOf:function(){called=NaN;return Infinity;},toString:function(){called=NaN;return Infinity;}};obj[Symbol.toPrimitive]=function(){called+=1;return \"1e\";};assert.sameValue(isNaN(obj),false,\"converted\");assert.sameValue(called,1);called=0;obj[Symbol.toPrimitive]=function(){called+=1;return false;};assert.sameValue(isNaN(obj),false,\"converted\");assert.sameValue(called,1);called=0;obj[Symbol.toPrimitive]=function(){called+=1;return -Infinity;};assert.sameValue(isNaN(obj),false,\"converted\");assert.sameValue(called,1);" =
    some false := by kernel_rfl


end JsProof.Test262.NumericGlobals.Tests

#print axioms JsProof.Test262.NumericGlobals.V
#print axioms JsProof.Test262.NumericGlobals.Predicate
#print axioms JsProof.Test262.NumericGlobals.Predicate.name
#print axioms JsProof.Test262.NumericGlobals.Predicate.inspect
#print axioms JsProof.Test262.NumericGlobals.argument
#print axioms JsProof.Test262.NumericGlobals.run
#print axioms JsProof.Test262.NumericGlobals.Numeric
#print axioms JsProof.Test262.NumericGlobals.Invoked
#print axioms JsProof.Test262.NumericGlobals.invoked_iff
#print axioms JsProof.Test262.NumericGlobals.Invoked.unique
#print axioms JsProof.Test262.NumericGlobals.boolean
#print axioms JsProof.Test262.NumericGlobals.finite_iff
#print axioms JsProof.Test262.NumericGlobals.nan_iff
#print axioms JsProof.Test262.NumericGlobals.raised
#print axioms JsProof.Test262.NumericGlobals.denied
#print axioms JsProof.Test262.NumericGlobals.numeric_text
#print axioms JsProof.Test262.NumericGlobals.missing
#print axioms JsProof.Test262.NumericGlobals.symbol
#print axioms JsProof.Test262.NumericGlobals.bigint
#print axioms JsProof.Test262.NumericGlobals.Event
#print axioms JsProof.Test262.NumericGlobals.Local
#print axioms JsProof.Test262.NumericGlobals.Store
#print axioms JsProof.Test262.NumericGlobals.proto
#print axioms JsProof.Test262.NumericGlobals.ordinary
#print axioms JsProof.Test262.NumericGlobals.symbolKey
#print axioms JsProof.Test262.NumericGlobals.realm
#print axioms JsProof.Test262.NumericGlobals.freshError
#print axioms JsProof.Test262.NumericGlobals.singleton
#print axioms JsProof.Test262.NumericGlobals.annotate
#print axioms JsProof.Test262.NumericGlobals.raiseTest
#print axioms JsProof.Test262.NumericGlobals.raised_fresh
#print axioms JsProof.Test262.NumericGlobals.getter
#print axioms JsProof.Test262.NumericGlobals.methods
#print axioms JsProof.Test262.NumericGlobals.body
#print axioms JsProof.Test262.NumericGlobals.conversion
#print axioms JsProof.Test262.NumericGlobals.codec
#print axioms JsProof.Test262.NumericGlobals.ops
#print axioms JsProof.Test262.NumericGlobals.lookup_iff
#print axioms JsProof.Test262.NumericGlobals.assign
#print axioms JsProof.Test262.NumericGlobals.assigned
#print axioms JsProof.Test262.NumericGlobals.Setup
#print axioms JsProof.Test262.NumericGlobals.Setup.heap
#print axioms JsProof.Test262.NumericGlobals.Invalid
#print axioms JsProof.Test262.NumericGlobals.Action
#print axioms JsProof.Test262.NumericGlobals.Action.receiver
#print axioms JsProof.Test262.NumericGlobals.hint
#print axioms JsProof.Test262.NumericGlobals.Action.setup
#print axioms JsProof.Test262.NumericGlobals.Action.install
#print axioms JsProof.Test262.NumericGlobals.Installed
#print axioms JsProof.Test262.NumericGlobals.installed_iff
#print axioms JsProof.Test262.NumericGlobals.Action.events
#print axioms JsProof.Test262.NumericGlobals.Action.expected
#print axioms JsProof.Test262.NumericGlobals.Action.counter
#print axioms JsProof.Test262.NumericGlobals.Action.allocation
#print axioms JsProof.Test262.NumericGlobals.Action.checks
#print axioms JsProof.Test262.NumericGlobals.Program
#print axioms JsProof.Test262.NumericGlobals.Program.probes
#print axioms JsProof.Test262.NumericGlobals.execute
#print axioms JsProof.Test262.NumericGlobals.Observed
#print axioms JsProof.Test262.NumericGlobals.executed_iff
#print axioms JsProof.Test262.NumericGlobals.trace
#print axioms JsProof.Test262.NumericGlobals.Steps
#print axioms JsProof.Test262.NumericGlobals.trace_iff
#print axioms JsProof.Test262.NumericGlobals.Steps.deterministic
#print axioms JsProof.Test262.NumericGlobals.Observed.once
#print axioms JsProof.Test262.NumericGlobals.Observed.invalid
#print axioms JsProof.Test262.NumericGlobals.Observed.abrupt
#print axioms JsProof.Test262.NumericGlobals.Runs
#print axioms JsProof.Test262.NumericGlobals.approved
#print axioms JsProof.Test262.NumericGlobals.approved_iff
#print axioms JsProof.Test262.NumericGlobals.lex
#print axioms JsProof.Test262.NumericGlobals.Read.Terms
#print axioms JsProof.Test262.NumericGlobals.Read.Parser
#print axioms JsProof.Test262.NumericGlobals.Read.bind
#print axioms JsProof.Test262.NumericGlobals.Read.funOpen
#print axioms JsProof.Test262.NumericGlobals.Read.key
#print axioms JsProof.Test262.NumericGlobals.Read.put
#print axioms JsProof.Test262.NumericGlobals.Read.declared
#print axioms JsProof.Test262.NumericGlobals.Read.same
#print axioms JsProof.Test262.NumericGlobals.Read.call
#print axioms JsProof.Test262.NumericGlobals.Read.raise
#print axioms JsProof.Test262.NumericGlobals.Read.throws
#print axioms JsProof.Test262.NumericGlobals.Read.field
#print axioms JsProof.Test262.NumericGlobals.Read.paired
#print axioms JsProof.Test262.NumericGlobals.Read.accessor
#print axioms JsProof.Test262.NumericGlobals.Read.rawSymbol
#print axioms JsProof.Test262.NumericGlobals.Read.invalid
#print axioms JsProof.Test262.NumericGlobals.Read.bad
#print axioms JsProof.Test262.NumericGlobals.Read.single
#print axioms JsProof.Test262.NumericGlobals.Read.flag
#print axioms JsProof.Test262.NumericGlobals.Read.scalar
#print axioms JsProof.Test262.NumericGlobals.Read.countBody
#print axioms JsProof.Test262.NumericGlobals.Read.counted
#print axioms JsProof.Test262.NumericGlobals.Read.reset
#print axioms JsProof.Test262.NumericGlobals.Read.poison
#print axioms JsProof.Test262.NumericGlobals.Read.beginCount
#print axioms JsProof.Test262.NumericGlobals.Read.many
#print axioms JsProof.Test262.NumericGlobals.Read.checks
#print axioms JsProof.Test262.NumericGlobals.Read.lines
#print axioms JsProof.Test262.NumericGlobals.Read.plan
#print axioms JsProof.Test262.NumericGlobals.parse
#print axioms JsProof.Test262.NumericGlobals.Pass
#print axioms JsProof.Test262.NumericGlobals.verified
#print axioms JsProof.Test262.NumericGlobals.Pass.replay
#print axioms JsProof.Test262.NumericGlobals.Pass.effects
#print axioms JsProof.Test262.NumericGlobals.Tests.inheritedRun
#print axioms JsProof.Test262.NumericGlobals.Tests.observedRun
