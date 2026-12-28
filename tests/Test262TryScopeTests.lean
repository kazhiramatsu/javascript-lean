import Test262TryScope
import Test262TryScopeEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryScope.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def dynamic (src : String) : Bool :=
  match lex src with
  | .ok ts => match TryScopeEval.parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def fixture (head block value : String) :=
  "var probeParam,probeBlock;var x=5;try{throw [];}catch([_=" ++ head ++ "]){" ++
  "probeBlock=function(){return x;};" ++ block ++ "}" ++
  "assert.sameValue(probeParam()," ++ value ++ ");assert.sameValue(probeBlock(),9);"

def probeExpr := "probeParam=function(){return x;}"
def direct (inner : String) := "(eval('" ++ inner ++ "')," ++ probeExpr ++ ")"

theorem captures : accepted (fixture probeExpr "let x=9;" "5") = true := by kernel_rfl

theorem varCapture : dynamic (fixture (direct "var x=7;") "var x=9;" "9") = true :=
  by kernel_rfl

theorem noOrdinaryEval : accepted (fixture (direct "var x=7;") "var x=9;" "9") =
    false := by kernel_rfl
theorem noImplicitEval : dynamic (fixture probeExpr "let x=9;" "5") = false := by kernel_rfl
theorem strictDisabled : ¬TryScopeEval.Pass true src := TryScopeEval.no_strict src
theorem skippedParameter : accepted (fixture probeExpr "let x=9;" "9") = false :=
  by kernel_rfl
theorem lexicalVar : accepted (fixture probeExpr "let x=9;var x=9;" "5") = false :=
  by kernel_rfl
theorem extraCode : dynamic (fixture (direct "var x=7;x=8;") "var x=9;" "9") =
    false := by kernel_rfl

def projected (v : String) :=
  "var x=1,probeParam;try{throw [4];}catch([x,_=" ++ probeExpr ++ "]){}" ++
  "x=3;assert.sameValue(x,3);assert.sameValue(probeParam()," ++ v ++ ");"

theorem firstField : accepted (projected "4") = true := by kernel_rfl
theorem sameNamed : accepted (projected "3") = false := by kernel_rfl
theorem suffix : accepted (projected "4" ++ "x=2;") = false := by kernel_rfl

end JsProof.Test262.TryScope.Tests

#print axioms JsProof.Test262.TryScope.Effect
#print axioms JsProof.Test262.TryScope.save
#print axioms JsProof.Test262.TryScope.Effect.update
#print axioms JsProof.Test262.TryScope.Changed
#print axioms JsProof.Test262.TryScope.do_assign
#print axioms JsProof.Test262.TryScope.update_iff
#print axioms JsProof.Test262.TryScope.Effects
#print axioms JsProof.Test262.TryScope.applyAll
#print axioms JsProof.Test262.TryScope.apply_iff
#print axioms JsProof.Test262.TryScope.saved
#print axioms JsProof.Test262.TryScope.Payload
#print axioms JsProof.Test262.TryScope.Pattern
#print axioms JsProof.Test262.TryScope.Pattern.code
#print axioms JsProof.Test262.TryScope.Pattern.hasX
#print axioms JsProof.Test262.TryScope.evalWrite
#print axioms JsProof.Test262.TryScope.eval_evidence
#print axioms JsProof.Test262.TryScope.asArray
#print axioms JsProof.Test262.TryScope.enter
#print axioms JsProof.Test262.TryScope.empty_default
#print axioms JsProof.Test262.TryScope.first_default
#print axioms JsProof.Test262.TryScope.parameter_retained
#print axioms JsProof.Test262.TryScope.lexical_tdz
#print axioms JsProof.Test262.TryScope.block_open
#print axioms JsProof.Test262.TryScope.Origin
#print axioms JsProof.Test262.TryScope.Origin.read
#print axioms JsProof.Test262.TryScope.Origin.Read
#print axioms JsProof.Test262.TryScope.global_iff
#print axioms JsProof.Test262.TryScope.read_iff
#print axioms JsProof.Test262.TryScope.Probe
#print axioms JsProof.Test262.TryScope.Probe.check
#print axioms JsProof.Test262.TryScope.probe_iff
#print axioms JsProof.Test262.TryScope.verify
#print axioms JsProof.Test262.TryScope.verify_iff
#print axioms JsProof.Test262.TryScope.Program
#print axioms JsProof.Test262.TryScope.hoist
#print axioms JsProof.Test262.TryScope.Program.initial
#print axioms JsProof.Test262.TryScope.Program.openBlock
#print axioms JsProof.Test262.TryScope.Program.begin
#print axioms JsProof.Test262.TryScope.Program.handler
#print axioms JsProof.Test262.TryScope.Program.run
#print axioms JsProof.Test262.TryScope.Program.Executed
#print axioms JsProof.Test262.TryScope.Program.Executed.flow
#print axioms JsProof.Test262.TryScope.run_iff
#print axioms JsProof.Test262.TryScope.usesClosure
#print axioms JsProof.Test262.TryScope.check
#print axioms JsProof.Test262.TryScope.Observed
#print axioms JsProof.Test262.TryScope.check_iff
#print axioms JsProof.Test262.TryScope.Reader
#print axioms JsProof.Test262.TryScope.lex
#print axioms JsProof.Test262.TryScope.probeName
#print axioms JsProof.Test262.TryScope.closure
#print axioms JsProof.Test262.TryScope.Header
#print axioms JsProof.Test262.TryScope.readVar
#print axioms JsProof.Test262.TryScope.varList
#print axioms JsProof.Test262.TryScope.headers
#print axioms JsProof.Test262.TryScope.Place
#print axioms JsProof.Test262.TryScope.Block
#print axioms JsProof.Test262.TryScope.Block.push
#print axioms JsProof.Test262.TryScope.instructions
#print axioms JsProof.Test262.TryScope.payload
#print axioms JsProof.Test262.TryScope.defaultCapture
#print axioms JsProof.Test262.TryScope.parameter
#print axioms JsProof.Test262.TryScope.probe
#print axioms JsProof.Test262.TryScope.moreProbes
#print axioms JsProof.Test262.TryScope.parseWith
#print axioms JsProof.Test262.TryScope.parse
#print axioms JsProof.Test262.TryScope.profile
#print axioms JsProof.Test262.TryScope.no_eval
#print axioms JsProof.Test262.TryScope.Pass
#print axioms JsProof.Test262.TryScope.pass_both
#print axioms JsProof.Test262.TryScope.replay
#print axioms JsProof.Test262.TryScope.global_path
#print axioms JsProof.Test262.TryScope.Changed.global_only
#print axioms JsProof.Test262.TryScope.Effects.global_only
#print axioms JsProof.Test262.TryScope.hoisted
#print axioms JsProof.Test262.TryScope.initial_parameter
#print axioms JsProof.Test262.TryScope.eval_default
#print axioms JsProof.Test262.TryScope.dynamic_catch
#print axioms JsProof.Test262.TryScopeEval.lex
#print axioms JsProof.Test262.TryScopeEval.Program
#print axioms JsProof.Test262.TryScopeEval.parse
#print axioms JsProof.Test262.TryScopeEval.check
#print axioms JsProof.Test262.TryScopeEval.Observed
#print axioms JsProof.Test262.TryScopeEval.check_iff
#print axioms JsProof.Test262.TryScopeEval.Pass
#print axioms JsProof.Test262.TryScopeEval.pass_sloppy
#print axioms JsProof.Test262.TryScopeEval.replay
#print axioms JsProof.Test262.TryScopeEval.no_strict
#print axioms JsProof.Test262.TryScopeEval.inner
#print axioms JsProof.Test262.TryScope.Tests.captures
#print axioms JsProof.Test262.TryScope.Tests.varCapture
#print axioms JsProof.Test262.TryScope.Tests.noOrdinaryEval
#print axioms JsProof.Test262.TryScope.Tests.noImplicitEval
#print axioms JsProof.Test262.TryScope.Tests.strictDisabled
#print axioms JsProof.Test262.TryScope.Tests.skippedParameter
#print axioms JsProof.Test262.TryScope.Tests.lexicalVar
#print axioms JsProof.Test262.TryScope.Tests.extraCode
#print axioms JsProof.Test262.TryScope.Tests.firstField
#print axioms JsProof.Test262.TryScope.Tests.sameNamed
#print axioms JsProof.Test262.TryScope.Tests.suffix
