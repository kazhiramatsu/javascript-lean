import Test262NumberGlobals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumberGlobals.Tests

open GeneratorMeta (V num str flag)

def program (s : String) : Option Program :=
  match lex s with
  | .error _ => none
  | .ok ts => parse ts

def test (mode : Bool) (s : String) : Option V := (program s).bind (run mode)
def either (s : String) := (program s).map check
def one (s : String) := (program s).map single

theorem mixed : either "var NaN;var Infinity;" = some true := by kernel_rfl
theorem untouched : one "var Infinity;var Infinity;" = some false := by kernel_rfl
theorem inherited : test true "var NaN;var Infinity;" = some (str "use strict") := by kernel_rfl
theorem start : test false "var NaN;var Infinity;" = some .undef := by kernel_rfl
theorem initialized : test false "var Infinity=5.0;" = some .undef := by kernel_rfl
theorem value : test false "var Infinity=3;Infinity='done';var NaN=8;" =
    some (str "done") := by kernel_rfl
theorem old : test false "NaN=true;Infinity=NaN;" =
    some (.primitive (.number .nan)) := by kernel_rfl
theorem blocked : test true "Infinity=false;" = none := by kernel_rfl
theorem property : test false "Number.NaN=3;if(Number.NaN===3){throw new Test262Error('x');}" =
    some .undef := by kernel_rfl
theorem unchanged : test false "Infinity=1;NaN=Infinity;" =
    some (.primitive (.number .posInfinity)) := by kernel_rfl
theorem sameNaN : one "Number.NaN=1;if(NaN===Number.NaN){throw new Test262Error('x');}" =
    some true := by kernel_rfl
theorem sameInf : one "Infinity=5;if(Infinity===Infinity){throw new Test262Error('x');}" =
    some false := by kernel_rfl
theorem strictWrites : either "var NaN;Number.NaN=NaN;" = some false := by kernel_rfl
theorem noLeft : one "var Number.NaN=1;" = none := by kernel_rfl
theorem hidden : one "NaN=Number.NaN;var Number;" = none := by kernel_rfl
theorem sloppiness : one "'use strict';Infinity=3;" = none := by kernel_rfl
theorem reserved : one "let Infinity=3;" = none := by kernel_rfl
theorem noFraction : one "NaN=1.1;" = none := by kernel_rfl
theorem loose : one "NaN=2;if(NaN==1){throw new Test262Error('x');}" = none := by kernel_rfl
theorem badThrow : one "NaN=0;if(NaN===0){throw\nnew Test262Error('x');}" = none := by kernel_rfl


end JsProof.Test262.NumberGlobals.Tests

#print axioms JsProof.Test262.NumberGlobals.Store
#print axioms JsProof.Test262.NumberGlobals.Binding
#print axioms JsProof.Test262.NumberGlobals.Binding.name
#print axioms JsProof.Test262.NumberGlobals.Target
#print axioms JsProof.Test262.NumberGlobals.Target.base
#print axioms JsProof.Test262.NumberGlobals.Target.slot
#print axioms JsProof.Test262.NumberGlobals.Target.current
#print axioms JsProof.Test262.NumberGlobals.globalObj
#print axioms JsProof.Test262.NumberGlobals.numberObj
#print axioms JsProof.Test262.NumberGlobals.initial
#print axioms JsProof.Test262.NumberGlobals.binding
#print axioms JsProof.Test262.NumberGlobals.existing
#print axioms JsProof.Test262.NumberGlobals.Resolves
#print axioms JsProof.Test262.NumberGlobals.resolves
#print axioms JsProof.Test262.NumberGlobals.locked
#print axioms JsProof.Test262.NumberGlobals.Load
#print axioms JsProof.Test262.NumberGlobals.load
#print axioms JsProof.Test262.NumberGlobals.report
#print axioms JsProof.Test262.NumberGlobals.Write
#print axioms JsProof.Test262.NumberGlobals.refused
#print axioms JsProof.Test262.NumberGlobals.write_iff
#print axioms JsProof.Test262.NumberGlobals.preserved
#print axioms JsProof.Test262.NumberGlobals.sloppy
#print axioms JsProof.Test262.NumberGlobals.strict
#print axioms JsProof.Test262.NumberGlobals.Expr
#print axioms JsProof.Test262.NumberGlobals.Expr.value
#print axioms JsProof.Test262.NumberGlobals.Evaluated
#print axioms JsProof.Test262.NumberGlobals.evaluate_iff
#print axioms JsProof.Test262.NumberGlobals.Statement
#print axioms JsProof.Test262.NumberGlobals.Statement.writes
#print axioms JsProof.Test262.NumberGlobals.Step
#print axioms JsProof.Test262.NumberGlobals.step
#print axioms JsProof.Test262.NumberGlobals.step_iff
#print axioms JsProof.Test262.NumberGlobals.strict_forbids
#print axioms JsProof.Test262.NumberGlobals.Attempt
#print axioms JsProof.Test262.NumberGlobals.strict_throws
#print axioms JsProof.Test262.NumberGlobals.Program
#print axioms JsProof.Test262.NumberGlobals.firstValue
#print axioms JsProof.Test262.NumberGlobals.execute
#print axioms JsProof.Test262.NumberGlobals.Flow
#print axioms JsProof.Test262.NumberGlobals.flow_iff
#print axioms JsProof.Test262.NumberGlobals.Declared
#print axioms JsProof.Test262.NumberGlobals.declared
#print axioms JsProof.Test262.NumberGlobals.run
#print axioms JsProof.Test262.NumberGlobals.Runs
#print axioms JsProof.Test262.NumberGlobals.silent
#print axioms JsProof.Test262.NumberGlobals.run_iff
#print axioms JsProof.Test262.NumberGlobals.Runs.preserved
#print axioms JsProof.Test262.NumberGlobals.strict_no_updates
#print axioms JsProof.Test262.NumberGlobals.strict_excludes
#print axioms JsProof.Test262.NumberGlobals.bare_value
#print axioms JsProof.Test262.NumberGlobals.initialized_value
#print axioms JsProof.Test262.NumberGlobals.assigned_value
#print axioms JsProof.Test262.NumberGlobals.Tokens
#print axioms JsProof.Test262.NumberGlobals.lex
#print axioms JsProof.Test262.NumberGlobals.Parser.binding
#print axioms JsProof.Test262.NumberGlobals.Parser.target
#print axioms JsProof.Test262.NumberGlobals.Parser.rhs
#print axioms JsProof.Test262.NumberGlobals.Parser.assignment
#print axioms JsProof.Test262.NumberGlobals.Parser.bad
#print axioms JsProof.Test262.NumberGlobals.Parser.statement
#print axioms JsProof.Test262.NumberGlobals.Parser.statements
#print axioms JsProof.Test262.NumberGlobals.parse
#print axioms JsProof.Test262.NumberGlobals.succeeds
#print axioms JsProof.Test262.NumberGlobals.single
#print axioms JsProof.Test262.NumberGlobals.check
#print axioms JsProof.Test262.NumberGlobals.Effects
#print axioms JsProof.Test262.NumberGlobals.succeeds_iff
#print axioms JsProof.Test262.NumberGlobals.check_iff
#print axioms JsProof.Test262.NumberGlobals.Pass
#print axioms JsProof.Test262.NumberGlobals.pass_both
#print axioms JsProof.Test262.NumberGlobals.pass_sloppy
#print axioms JsProof.Test262.NumberGlobals.replay
#print axioms JsProof.Test262.NumberGlobals.separate
#print axioms JsProof.Test262.NumberGlobals.Tests.mixed
#print axioms JsProof.Test262.NumberGlobals.Tests.untouched
#print axioms JsProof.Test262.NumberGlobals.Tests.inherited
#print axioms JsProof.Test262.NumberGlobals.Tests.start
#print axioms JsProof.Test262.NumberGlobals.Tests.initialized
#print axioms JsProof.Test262.NumberGlobals.Tests.value
#print axioms JsProof.Test262.NumberGlobals.Tests.old
#print axioms JsProof.Test262.NumberGlobals.Tests.blocked
#print axioms JsProof.Test262.NumberGlobals.Tests.property
#print axioms JsProof.Test262.NumberGlobals.Tests.unchanged
#print axioms JsProof.Test262.NumberGlobals.Tests.sameNaN
#print axioms JsProof.Test262.NumberGlobals.Tests.sameInf
#print axioms JsProof.Test262.NumberGlobals.Tests.strictWrites
#print axioms JsProof.Test262.NumberGlobals.Tests.noLeft
#print axioms JsProof.Test262.NumberGlobals.Tests.hidden
#print axioms JsProof.Test262.NumberGlobals.Tests.sloppiness
#print axioms JsProof.Test262.NumberGlobals.Tests.reserved
#print axioms JsProof.Test262.NumberGlobals.Tests.noFraction
#print axioms JsProof.Test262.NumberGlobals.Tests.loose
#print axioms JsProof.Test262.NumberGlobals.Tests.badThrow
