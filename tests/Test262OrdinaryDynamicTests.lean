import Test262OrdinaryDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.OrdinaryDynamic.Tests


open FunctionAccess (Mode)
def accepted (m : Mode) (s : String) : Bool :=
  match lex s with
  | .ok ts => match read m ts with
    | some p => check p
    | none => false
  | .error _ => false

def nested (d : String) :=
  "assert.throws(SyntaxError,function(){eval('var _13_0_13_fun = new Function(\" \",\"" ++
    d ++ "eval=93;\");_13_0_13_fun();');});"

theorem two_layers : accepted .sloppy (nested "\\'use strict\\';") = true := by kernel_rfl
theorem missing_directive : accepted .sloppy (nested "") = false := by kernel_rfl

def created (directive : String) :=
  "var _13_0_4_17_fun = new Function('" ++ directive ++ "eval = 18;');"

theorem idle : accepted .strict (created "") = true := by kernel_rfl
theorem construction_error :
    accepted .strict (created "\"use strict\";") = false := by kernel_rfl
theorem wrong_mode : accepted .sloppy (created "") = false := by kernel_rfl

def escaped (rest : String) :=
  "var funcA=eval('function __func\\u0041(__arg){return __arg;};__funcA" ++ rest ++
    "');if(typeof funcA!=='function'){throw new Test262Error('miss');}"

theorem decoded_identifier : accepted .both (escaped "") = true := by kernel_rfl
theorem trailing_payload : accepted .both (escaped ";42") = false := by kernel_rfl
theorem strict_hides :
    (publish true true).own nameKey = none ∧
    (publish true false).own nameKey = some (.data LexicalDynamic.created true true true) :=
  ⟨rfl,rfl⟩

theorem script_value :
    (required true (.build .topDeclaration false 8)).completion =
      GeneratorMeta.str "use strict" := rfl


def directProbe (tail : String) :=
  "eval('function __func\\u0041 ( __arg ) { return __arg; };');" ++
  "if(typeof __funcA!=='function'){throw new Test262Error('not exported');}" ++ tail

theorem full_probe : accepted .sloppy (directProbe "") = true := by kernel_rfl
theorem full_probe_no_tail : accepted .sloppy (directProbe "true;") = false := by kernel_rfl
theorem full_probe_no_strict : accepted .strict (directProbe "") = false := by kernel_rfl

end JsProof.Test262.OrdinaryDynamic.Tests

#print axioms JsProof.Test262.OrdinaryDynamic.Site
#print axioms JsProof.Test262.OrdinaryDynamic.Site.id
#print axioms JsProof.Test262.OrdinaryDynamic.Site.top
#print axioms JsProof.Test262.OrdinaryDynamic.Site.expectsSyntax
#print axioms JsProof.Test262.OrdinaryDynamic.Site.caller
#print axioms JsProof.Test262.OrdinaryDynamic.Site.parameter
#print axioms JsProof.Test262.OrdinaryDynamic.Site.invoke
#print axioms JsProof.Test262.OrdinaryDynamic.Site.mode
#print axioms JsProof.Test262.OrdinaryDynamic.assignment
#print axioms JsProof.Test262.OrdinaryDynamic.Report
#print axioms JsProof.Test262.OrdinaryDynamic.launch
#print axioms JsProof.Test262.OrdinaryDynamic.prepare
#print axioms JsProof.Test262.OrdinaryDynamic.compile
#print axioms JsProof.Test262.OrdinaryDynamic.independent
#print axioms JsProof.Test262.OrdinaryDynamic.error_iff
#print axioms JsProof.Test262.OrdinaryDynamic.executed
#print axioms JsProof.Test262.OrdinaryDynamic.expected
#print axioms JsProof.Test262.OrdinaryDynamic.compiled
#print axioms JsProof.Test262.OrdinaryDynamic.compiled_iff
#print axioms JsProof.Test262.OrdinaryDynamic.untouched
#print axioms JsProof.Test262.OrdinaryDynamic.target
#print axioms JsProof.Test262.OrdinaryDynamic.bindFailure
#print axioms JsProof.Test262.OrdinaryDynamic.rejectName
#print axioms JsProof.Test262.OrdinaryDynamic.name_early
#print axioms JsProof.Test262.OrdinaryDynamic.Scope
#print axioms JsProof.Test262.OrdinaryDynamic.introduce
#print axioms JsProof.Test262.OrdinaryDynamic.Scope.resolve
#print axioms JsProof.Test262.OrdinaryDynamic.introduced
#print axioms JsProof.Test262.OrdinaryDynamic.decl
#print axioms JsProof.Test262.OrdinaryDynamic.aliasKey
#print axioms JsProof.Test262.OrdinaryDynamic.nameKey
#print axioms JsProof.Test262.OrdinaryDynamic.prelude
#print axioms JsProof.Test262.OrdinaryDynamic.evalEnd
#print axioms JsProof.Test262.OrdinaryDynamic.projected
#print axioms JsProof.Test262.OrdinaryDynamic.publish
#print axioms JsProof.Test262.OrdinaryDynamic.exact_projection
#print axioms JsProof.Test262.OrdinaryDynamic.alias_return
#print axioms JsProof.Test262.OrdinaryDynamic.identity
#print axioms JsProof.Test262.OrdinaryDynamic.inspect
#print axioms JsProof.Test262.OrdinaryDynamic.declaration
#print axioms JsProof.Test262.OrdinaryDynamic.declared
#print axioms JsProof.Test262.OrdinaryDynamic.Program
#print axioms JsProof.Test262.OrdinaryDynamic.Program.mode
#print axioms JsProof.Test262.OrdinaryDynamic.sameMode
#print axioms JsProof.Test262.OrdinaryDynamic.sameMode_iff
#print axioms JsProof.Test262.OrdinaryDynamic.run
#print axioms JsProof.Test262.OrdinaryDynamic.required
#print axioms JsProof.Test262.OrdinaryDynamic.Observed
#print axioms JsProof.Test262.OrdinaryDynamic.check
#print axioms JsProof.Test262.OrdinaryDynamic.check_iff
#print axioms JsProof.Test262.OrdinaryDynamic.all_modes
#print axioms JsProof.Test262.OrdinaryDynamic.fromBody
#print axioms JsProof.Test262.OrdinaryDynamic.complete
#print axioms JsProof.Test262.OrdinaryDynamic.Read.build
#print axioms JsProof.Test262.OrdinaryDynamic.Read.directive
#print axioms JsProof.Test262.OrdinaryDynamic.Read.nestedBuild
#print axioms JsProof.Test262.OrdinaryDynamic.Read.innerBuild
#print axioms JsProof.Test262.OrdinaryDynamic.Read.nestedComplete
#print axioms JsProof.Test262.OrdinaryDynamic.Read.expression
#print axioms JsProof.Test262.OrdinaryDynamic.Read.evalExpression
#print axioms JsProof.Test262.OrdinaryDynamic.Read.identity
#print axioms JsProof.Test262.OrdinaryDynamic.Read.readIdentity
#print axioms JsProof.Test262.OrdinaryDynamic.Read.expressionComplete
#print axioms JsProof.Test262.OrdinaryDynamic.Read.identityComplete
#print axioms JsProof.Test262.OrdinaryDynamic.lex
#print axioms JsProof.Test262.OrdinaryDynamic.Literal
#print axioms JsProof.Test262.OrdinaryDynamic.Literal.decode
#print axioms JsProof.Test262.OrdinaryDynamic.Recovered
#print axioms JsProof.Test262.OrdinaryDynamic.recovered
#print axioms JsProof.Test262.OrdinaryDynamic.Read.thrown
#print axioms JsProof.Test262.OrdinaryDynamic.Read.endThrown
#print axioms JsProof.Test262.OrdinaryDynamic.Read.callEval
#print axioms JsProof.Test262.OrdinaryDynamic.Read.constructor
#print axioms JsProof.Test262.OrdinaryDynamic.Read.badName
#print axioms JsProof.Test262.OrdinaryDynamic.Read.unicode
#print axioms JsProof.Test262.OrdinaryDynamic.grammar
#print axioms JsProof.Test262.OrdinaryDynamic.read
#print axioms JsProof.Test262.OrdinaryDynamic.read_iff
#print axioms JsProof.Test262.OrdinaryDynamic.Pass
#print axioms JsProof.Test262.OrdinaryDynamic.pass
#print axioms JsProof.Test262.OrdinaryDynamic.pass_both
#print axioms JsProof.Test262.OrdinaryDynamic.replay
#print axioms JsProof.Test262.OrdinaryDynamic.Pass.trace
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.two_layers
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.missing_directive
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.idle
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.construction_error
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.wrong_mode
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.decoded_identifier
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.trailing_payload
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.strict_hides
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.script_value

#print axioms JsProof.Test262.OrdinaryDynamic.finished
#print axioms JsProof.Test262.OrdinaryDynamic.finished_iff
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.directProbe
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.full_probe
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.full_probe_no_tail
#print axioms JsProof.Test262.OrdinaryDynamic.Tests.full_probe_no_strict
