import Test262BlockRedeclare
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockRedeclare.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


theorem repeated :
    accepts "var f;var f;function f(){} var f;var f;" = true := by kernel_rfl

theorem blockSwitch :
    accepts "switch(true){case true:function g(){}}" = true := by kernel_rfl

theorem callerState :
    accepts "function x(){ {var f;var f} var f; }" = true := by kernel_rfl

theorem nestedBlock :
    accepts "{ { var f; } var f }" = true := by kernel_rfl

theorem staleStrict :
    result true (.ordinary 0 1) ≠ .undef := by decide

theorem noInitialization :
    accepts "{var f;var f=1;}" = false := by kernel_rfl

theorem noExtraCall :
    accepts "function x(){{var f}} x();" = false := by kernel_rfl

theorem noOtherBranch :
    accepts "switch(true){case false:function g(){}}" = false := by kernel_rfl

theorem noMissingSeparation :
    accepts "{var f var f}" = false := by kernel_rfl

theorem noLexicalConflict :
    accepts "{let f;var f;}" = false := by kernel_rfl


end JsProof.Test262.BlockRedeclare.Tests

#print axioms JsProof.Test262.BlockRedeclare.Kind
#print axioms JsProof.Test262.BlockRedeclare.collapse
#print axioms JsProof.Test262.BlockRedeclare.function_first
#print axioms JsProof.Test262.BlockRedeclare.vars
#print axioms JsProof.Test262.BlockRedeclare.duplicates
#print axioms JsProof.Test262.BlockRedeclare.either_order
#print axioms JsProof.Test262.BlockRedeclare.Program
#print axioms JsProof.Test262.BlockRedeclare.Program.global
#print axioms JsProof.Test262.BlockRedeclare.Program.name
#print axioms JsProof.Test262.BlockRedeclare.clause
#print axioms JsProof.Test262.BlockRedeclare.selected
#print axioms JsProof.Test262.BlockRedeclare.directive
#print axioms JsProof.Test262.BlockRedeclare.Program.last
#print axioms JsProof.Test262.BlockRedeclare.result
#print axioms JsProof.Test262.BlockRedeclare.declaration_value
#print axioms JsProof.Test262.BlockRedeclare.switch_value
#print axioms JsProof.Test262.BlockRedeclare.ScriptState
#print axioms JsProof.Test262.BlockRedeclare.start
#print axioms JsProof.Test262.BlockRedeclare.proto
#print axioms JsProof.Test262.BlockRedeclare.idFn
#print axioms JsProof.Test262.BlockRedeclare.fnValue
#print axioms JsProof.Test262.BlockRedeclare.data
#print axioms JsProof.Test262.BlockRedeclare.allocate
#print axioms JsProof.Test262.BlockRedeclare.createFn
#print axioms JsProof.Test262.BlockRedeclare.Defined
#print axioms JsProof.Test262.BlockRedeclare.created_iff
#print axioms JsProof.Test262.BlockRedeclare.Pair
#print axioms JsProof.Test262.BlockRedeclare.fresh_pair
#print axioms JsProof.Test262.BlockRedeclare.Defined.pair
#print axioms JsProof.Test262.BlockRedeclare.variableState
#print axioms JsProof.Test262.BlockRedeclare.marker
#print axioms JsProof.Test262.BlockRedeclare.executeSwitch
#print axioms JsProof.Test262.BlockRedeclare.declaration_reached
#print axioms JsProof.Test262.BlockRedeclare.strict_switch
#print axioms JsProof.Test262.BlockRedeclare.legacy
#print axioms JsProof.Test262.BlockRedeclare.alias_ready
#print axioms JsProof.Test262.BlockRedeclare.web_switch
#print axioms JsProof.Test262.BlockRedeclare.evaluate
#print axioms JsProof.Test262.BlockRedeclare.order_invariant
#print axioms JsProof.Test262.BlockRedeclare.single_var
#print axioms JsProof.Test262.BlockRedeclare.dormant
#print axioms JsProof.Test262.BlockRedeclare.postFn
#print axioms JsProof.Test262.BlockRedeclare.post
#print axioms JsProof.Test262.BlockRedeclare.ordinary_installed
#print axioms JsProof.Test262.BlockRedeclare.dormant_installed
#print axioms JsProof.Test262.BlockRedeclare.legacy_installed
#print axioms JsProof.Test262.BlockRedeclare.finished
#print axioms JsProof.Test262.BlockRedeclare.expected
#print axioms JsProof.Test262.BlockRedeclare.own
#print axioms JsProof.Test262.BlockRedeclare.leaked
#print axioms JsProof.Test262.BlockRedeclare.expectedResult
#print axioms JsProof.Test262.BlockRedeclare.Trace
#print axioms JsProof.Test262.BlockRedeclare.trace
#print axioms JsProof.Test262.BlockRedeclare.dormant_local
#print axioms JsProof.Test262.BlockRedeclare.switched
#print axioms JsProof.Test262.BlockRedeclare.lex
#print axioms JsProof.Test262.BlockRedeclare.Read.blockList
#print axioms JsProof.Test262.BlockRedeclare.Read.blocks
#print axioms JsProof.Test262.BlockRedeclare.Read.topVars
#print axioms JsProof.Test262.BlockRedeclare.Read.ordinary
#print axioms JsProof.Test262.BlockRedeclare.Read.switched
#print axioms JsProof.Test262.BlockRedeclare.Read.script
#print axioms JsProof.Test262.BlockRedeclare.parse
#print axioms JsProof.Test262.BlockRedeclare.parse_iff
#print axioms JsProof.Test262.BlockRedeclare.inspect
#print axioms JsProof.Test262.BlockRedeclare.inspect_iff
#print axioms JsProof.Test262.BlockRedeclare.check
#print axioms JsProof.Test262.BlockRedeclare.check_iff
#print axioms JsProof.Test262.BlockRedeclare.Pass
#print axioms JsProof.Test262.BlockRedeclare.pass_both
#print axioms JsProof.Test262.BlockRedeclare.replay
#print axioms JsProof.Test262.BlockRedeclare.Pass.effects
#print axioms JsProof.Test262.BlockRedeclare.Tests.repeated
#print axioms JsProof.Test262.BlockRedeclare.Tests.blockSwitch
#print axioms JsProof.Test262.BlockRedeclare.Tests.callerState
#print axioms JsProof.Test262.BlockRedeclare.Tests.nestedBlock
#print axioms JsProof.Test262.BlockRedeclare.Tests.staleStrict
#print axioms JsProof.Test262.BlockRedeclare.Tests.noInitialization
#print axioms JsProof.Test262.BlockRedeclare.Tests.noExtraCall
#print axioms JsProof.Test262.BlockRedeclare.Tests.noOtherBranch
#print axioms JsProof.Test262.BlockRedeclare.Tests.noMissingSeparation
#print axioms JsProof.Test262.BlockRedeclare.Tests.noLexicalConflict
