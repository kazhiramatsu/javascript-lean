import Test262EvalPreflight
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalPreflight.Tests

open FunctionAccess (Mode)

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

theorem strictShadow :
    accepts .strict " {let x; {eval(\"var x;\");}} " = true := by kernel_rfl

theorem noCommit :
    accepts .sloppy ("try{eval('var shouldNotBeDefined;function NaN(){ }');}catch(e){}" ++
      "assert.sameValue(Object.getOwnPropertyDescriptor(this,'shouldNotBeDefined'),undefined);") =
      true := by kernel_rfl
theorem blockedLocal :
    accepts .sloppy ("assert.throws(SyntaxError,function(){ {let x; {eval('var x;');} } });") =
      true := by kernel_rfl

theorem caughtGenerator :
    accepts .sloppy ("var error; try{ eval('function *NaN(){}'); } catch(e){ error=e; } " ++
      "assert(error instanceof TypeError);") = true := by kernel_rfl

theorem sealedCall :
    accepts .both ("var nonExtensible; try{ Object.preventExtensions(this);" ++
      "nonExtensible=!Object.isExtensible(this); }catch(e){ nonExtensible=false; }" ++
      "if(nonExtensible){assert.throws(TypeError,function(){" ++
      "(0,eval)('var unlikelyVariableName;');});}") = true := by kernel_rfl

theorem indirect :
    accepts .both "{let x;{(0,eval)(\"var x\");}}" = true := by kernel_rfl

theorem preservedDirective :
    accepts .both "let x; (0,eval)(\"'use strict';var x;\");" = true := by kernel_rfl

theorem unresolvedConflict :
    accepts .both "let x; (0,eval)(\"var x;\");" = false := by kernel_rfl

theorem wrongRoute :
    accepts .sloppy ("assert.throws(SyntaxError,function(){ {let x; {(0,eval)('var x;');} } });") =
      false := by kernel_rfl

theorem wrongMode :
    accepts .strict "let x;eval('var x;doSomething()');" = false := by kernel_rfl

theorem strictCaller :
    accepts .both "let x;eval('var x;');" = false := by kernel_rfl

theorem swallowedSideEffect :
    accepts .sloppy ("try{eval('var shouldNotBeDefined;function NaN(){ }');}catch(e){e=0;}" ++
      "assert.sameValue(Object.getOwnPropertyDescriptor(this,'shouldNotBeDefined'),undefined);") =
      false := by kernel_rfl

theorem wrongDescriptor :
    accepts .sloppy ("try{eval('var shouldNotBeDefined;function NaN(){ }');}catch(e){}" ++
      "assert.sameValue(Object.getOwnPropertyDescriptor(this,'unknown'),undefined);") =
      false := by kernel_rfl

theorem clashWins :
    preflight {globalNames := ["x"]} true false realm
      [⟨.ordinary,"NaN"⟩,⟨.binding,"x"⟩] = .syntaxError := by kernel_rfl

theorem absentAfterSeal :
    preflight {} true false {realm with extensible := false}
      [⟨.binding,"x"⟩] = .typeError := by kernel_rfl

theorem protectedVariable :
    preflight {} true false {realm with extensible := false}
      [⟨.binding,"NaN"⟩] = .ready .global := by kernel_rfl

theorem nonconfigurableAccessor :
    canFunction (realm.put (GeneratorMeta.key "x") (.accessor none none true false))
      "x" = false := by kernel_rfl

theorem repeated :
    preflight {} true false (realm.put (GeneratorMeta.key "x") (.data .undef true true false))
      [⟨.ordinary,"x"⟩,⟨.binding,"x"⟩,⟨.generator,"x"⟩] = .ready .global := by kernel_rfl

end JsProof.Test262.EvalPreflight.Tests

#print axioms JsProof.Test262.EvalPreflight.Kind
#print axioms JsProof.Test262.EvalPreflight.Name
#print axioms JsProof.Test262.EvalPreflight.canVar
#print axioms JsProof.Test262.EvalPreflight.canFunction
#print axioms JsProof.Test262.EvalPreflight.function_var
#print axioms JsProof.Test262.EvalPreflight.allowed
#print axioms JsProof.Test262.EvalPreflight.Definable
#print axioms JsProof.Test262.EvalPreflight.definable_iff
#print axioms JsProof.Test262.EvalPreflight.Destination
#print axioms JsProof.Test262.EvalPreflight.Scope
#print axioms JsProof.Test262.EvalPreflight.Scope.destination
#print axioms JsProof.Test262.EvalPreflight.Scope.interval
#print axioms JsProof.Test262.EvalPreflight.noClash
#print axioms JsProof.Test262.EvalPreflight.noClash_iff
#print axioms JsProof.Test262.EvalPreflight.Verdict
#print axioms JsProof.Test262.EvalPreflight.preflight
#print axioms JsProof.Test262.EvalPreflight.syntax_iff
#print axioms JsProof.Test262.EvalPreflight.type_iff
#print axioms JsProof.Test262.EvalPreflight.ready_iff
#print axioms JsProof.Test262.EvalPreflight.isolated
#print axioms JsProof.Test262.EvalPreflight.Body
#print axioms JsProof.Test262.EvalPreflight.known
#print axioms JsProof.Test262.EvalPreflight.header
#print axioms JsProof.Test262.EvalPreflight.declarations
#print axioms JsProof.Test262.EvalPreflight.readBody
#print axioms JsProof.Test262.EvalPreflight.Recovered
#print axioms JsProof.Test262.EvalPreflight.recovered
#print axioms JsProof.Test262.EvalPreflight.decode
#print axioms JsProof.Test262.EvalPreflight.decoded
#print axioms JsProof.Test262.EvalPreflight.Shell
#print axioms JsProof.Test262.EvalPreflight.Shell.place
#print axioms JsProof.Test262.EvalPreflight.Shell.sealed
#print axioms JsProof.Test262.EvalPreflight.Shell.slots
#print axioms JsProof.Test262.EvalPreflight.Shell.typed
#print axioms JsProof.Test262.EvalPreflight.Scenario
#print axioms JsProof.Test262.EvalPreflight.Program
#print axioms JsProof.Test262.EvalPreflight.lex
#print axioms JsProof.Test262.EvalPreflight.Read.invoke
#print axioms JsProof.Test262.EvalPreflight.Read.descriptor
#print axioms JsProof.Test262.EvalPreflight.Read.untouched
#print axioms JsProof.Test262.EvalPreflight.Read.catchType
#print axioms JsProof.Test262.EvalPreflight.Read.assertStart
#print axioms JsProof.Test262.EvalPreflight.Read.helperType
#print axioms JsProof.Test262.EvalPreflight.Read.prevent
#print axioms JsProof.Test262.EvalPreflight.Read.localX
#print axioms JsProof.Test262.EvalPreflight.Read.localThrow
#print axioms JsProof.Test262.EvalPreflight.Read.block
#print axioms JsProof.Test262.EvalPreflight.Read.outer
#print axioms JsProof.Test262.EvalPreflight.Read.script
#print axioms JsProof.Test262.EvalPreflight.Read.admitted
#print axioms JsProof.Test262.EvalPreflight.read
#print axioms JsProof.Test262.EvalPreflight.read_iff
#print axioms JsProof.Test262.EvalPreflight.validated
#print axioms JsProof.Test262.EvalPreflight.ErrorKind
#print axioms JsProof.Test262.EvalPreflight.ErrorKind.ctor
#print axioms JsProof.Test262.EvalPreflight.ErrorKind.verdict
#print axioms JsProof.Test262.EvalPreflight.ErrorKind.instanceObject
#print axioms JsProof.Test262.EvalPreflight.errors
#print axioms JsProof.Test262.EvalPreflight.nan
#print axioms JsProof.Test262.EvalPreflight.realm
#print axioms JsProof.Test262.EvalPreflight.nan_restricted
#print axioms JsProof.Test262.EvalPreflight.prep
#print axioms JsProof.Test262.EvalPreflight.State
#print axioms JsProof.Test262.EvalPreflight.Shell.outer
#print axioms JsProof.Test262.EvalPreflight.enter
#print axioms JsProof.Test262.EvalPreflight.code
#print axioms JsProof.Test262.EvalPreflight.failure
#print axioms JsProof.Test262.EvalPreflight.failure_heap
#print axioms JsProof.Test262.EvalPreflight.details
#print axioms JsProof.Test262.EvalPreflight.distinct
#print axioms JsProof.Test262.EvalPreflight.commit
#print axioms JsProof.Test262.EvalPreflight.install
#print axioms JsProof.Test262.EvalPreflight.evaluate
#print axioms JsProof.Test262.EvalPreflight.engine
#print axioms JsProof.Test262.EvalPreflight.abort
#print axioms JsProof.Test262.EvalPreflight.Scenario.destination
#print axioms JsProof.Test262.EvalPreflight.Scenario.expect
#print axioms JsProof.Test262.EvalPreflight.value
#print axioms JsProof.Test262.EvalPreflight.mark
#print axioms JsProof.Test262.EvalPreflight.reported
#print axioms JsProof.Test262.EvalPreflight.observe
#print axioms JsProof.Test262.EvalPreflight.Scenario.strict
#print axioms JsProof.Test262.EvalPreflight.Scenario.gate
#print axioms JsProof.Test262.EvalPreflight.Scenario.execute
#print axioms JsProof.Test262.EvalPreflight.run
#print axioms JsProof.Test262.EvalPreflight.Witness
#print axioms JsProof.Test262.EvalPreflight.run_iff
#print axioms JsProof.Test262.EvalPreflight.Witness.no_declarations
#print axioms JsProof.Test262.EvalPreflight.Witness.installed
#print axioms JsProof.Test262.EvalPreflight.works
#print axioms JsProof.Test262.EvalPreflight.Observed
#print axioms JsProof.Test262.EvalPreflight.works_iff
#print axioms JsProof.Test262.EvalPreflight.check
#print axioms JsProof.Test262.EvalPreflight.check_iff
#print axioms JsProof.Test262.EvalPreflight.Pass
#print axioms JsProof.Test262.EvalPreflight.pass
#print axioms JsProof.Test262.EvalPreflight.pass_both
#print axioms JsProof.Test262.EvalPreflight.replay
#print axioms JsProof.Test262.EvalPreflight.exact_body
#print axioms JsProof.Test262.EvalPreflight.Result
#print axioms JsProof.Test262.EvalPreflight.Pass.effects
#print axioms JsProof.Test262.EvalPreflight.Tests.strictShadow
#print axioms JsProof.Test262.EvalPreflight.Tests.noCommit
#print axioms JsProof.Test262.EvalPreflight.Tests.blockedLocal
#print axioms JsProof.Test262.EvalPreflight.Tests.caughtGenerator
#print axioms JsProof.Test262.EvalPreflight.Tests.sealedCall
#print axioms JsProof.Test262.EvalPreflight.Tests.indirect
#print axioms JsProof.Test262.EvalPreflight.Tests.preservedDirective
#print axioms JsProof.Test262.EvalPreflight.Tests.unresolvedConflict
#print axioms JsProof.Test262.EvalPreflight.Tests.wrongRoute
#print axioms JsProof.Test262.EvalPreflight.Tests.wrongMode
#print axioms JsProof.Test262.EvalPreflight.Tests.strictCaller
#print axioms JsProof.Test262.EvalPreflight.Tests.swallowedSideEffect
#print axioms JsProof.Test262.EvalPreflight.Tests.wrongDescriptor
#print axioms JsProof.Test262.EvalPreflight.Tests.clashWins
#print axioms JsProof.Test262.EvalPreflight.Tests.absentAfterSeal
#print axioms JsProof.Test262.EvalPreflight.Tests.protectedVariable
#print axioms JsProof.Test262.EvalPreflight.Tests.nonconfigurableAccessor
#print axioms JsProof.Test262.EvalPreflight.Tests.repeated
