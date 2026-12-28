import Test262FunctionResolution
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionResolution.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def declarations (expected : String) :=
  "if(__func()!==\"" ++ expected ++ "\"){throw new Test262Error('wrong'+__func());}" ++
  "function __func(){return 'early'};" ++
  "function __\\u0066unc(){return 'late'};"

theorem selected : accepted .both (declarations "late") = true := by kernel_rfl
theorem reject_first : accepted .both (declarations "early") = false := by kernel_rfl

theorem extra : accepted .both (declarations "late" ++ "throw 1;") = false := by kernel_rfl
theorem helper_exclusive : accepted .sloppy (declarations "late") = false := by kernel_rfl
theorem no_capture : accepted .both
    "function __func(){var x=null;return\nx;}\ntry{var x=__func();}catch(e){throw new Test262Error('x'+e);}" =
    false := by kernel_rfl

def deletion :=
  "ALIVE='a'\nfunction __func(){return ALIVE;};" ++
  "if(delete __func){throw new Test262Error('delete');}" ++
  "if(__func()!==ALIVE){throw new Test262Error('gone'+__func());}"

theorem individual : accepted .sloppy deletion = true := by kernel_rfl
theorem delete_not_strict : accepted .both deletion = false := by kernel_rfl

theorem no_publication : check (.confined) = true := by kernel_rfl
theorem early_only : check (.expressions false [1] [2] [2] [2]) = false := by kernel_rfl
theorem wrong_throw : check (.throwText [1] [2]) = false := by kernel_rfl
theorem unpublished : check (.privateExpr 0 [] []) = false := by kernel_rfl
theorem no_dormant_number : accepted .both
  "function __func(){1};if(typeof __func!=='function'){throw new Test262Error('bad'+typeof __func);}" =
  false := by kernel_rfl

theorem two_names : Last.select "f" [("f",1),("g",3),("f",2),("g",9)] = some 2 := by kernel_rfl
theorem preserved : Effects.initializer "x"
    (Effects.abrupt true (.primitive .null) (Effects.setX false (.primitive .undef)))
    (VariableGlobal.global "x") =
    some (.error (.primitive .null),VariableGlobal.global "x") := (Effects.throws ..).2


end JsProof.Test262.FunctionResolution.Tests

#print axioms JsProof.Test262.FunctionResolution.Last.select
#print axioms JsProof.Test262.FunctionResolution.Last.NoName
#print axioms JsProof.Test262.FunctionResolution.Last.absent
#print axioms JsProof.Test262.FunctionResolution.Last.latest
#print axioms JsProof.Test262.FunctionResolution.Last.last
#print axioms JsProof.Test262.FunctionResolution.Last.create
#print axioms JsProof.Test262.FunctionResolution.Last.resolve
#print axioms JsProof.Test262.FunctionResolution.Last.call
#print axioms JsProof.Test262.FunctionResolution.Last.survives
#print axioms JsProof.Test262.FunctionResolution.string
#print axioms JsProof.Test262.FunctionResolution.assign
#print axioms JsProof.Test262.FunctionResolution.defined
#print axioms JsProof.Test262.FunctionResolution.installed
#print axioms JsProof.Test262.FunctionResolution.Repeated.run
#print axioms JsProof.Test262.FunctionResolution.Repeated.twice
#print axioms JsProof.Test262.FunctionResolution.Repeated.oldCall
#print axioms JsProof.Test262.FunctionResolution.Repeated.earlier
#print axioms JsProof.Test262.FunctionResolution.Repeated.twoCalls
#print axioms JsProof.Test262.FunctionResolution.Repeated.both
#print axioms JsProof.Test262.FunctionResolution.Expression.initial
#print axioms JsProof.Test262.FunctionResolution.Expression.attempt
#print axioms JsProof.Test262.FunctionResolution.Expression.install
#print axioms JsProof.Test262.FunctionResolution.Expression.run
#print axioms JsProof.Test262.FunctionResolution.Expression.changes
#print axioms JsProof.Test262.FunctionResolution.Expression.named
#print axioms JsProof.Test262.FunctionResolution.Expression.privateResult
#print axioms JsProof.Test262.FunctionResolution.Expression.hidden
#print axioms JsProof.Test262.FunctionResolution.Override.globalRun
#print axioms JsProof.Test262.FunctionResolution.Override.localRun
#print axioms JsProof.Test262.FunctionResolution.Override.overwrite
#print axioms JsProof.Test262.FunctionResolution.Method.stored
#print axioms JsProof.Test262.FunctionResolution.Method.run
#print axioms JsProof.Test262.FunctionResolution.Method.identity
#print axioms JsProof.Test262.FunctionResolution.Effects.Action
#print axioms JsProof.Test262.FunctionResolution.Effects.getX
#print axioms JsProof.Test262.FunctionResolution.Effects.setX
#print axioms JsProof.Test262.FunctionResolution.Effects.localCall
#print axioms JsProof.Test262.FunctionResolution.Effects.returnX
#print axioms JsProof.Test262.FunctionResolution.Effects.abrupt
#print axioms JsProof.Test262.FunctionResolution.Effects.initializer
#print axioms JsProof.Test262.FunctionResolution.Effects.throws
#print axioms JsProof.Test262.FunctionResolution.Effects.local_result
#print axioms JsProof.Test262.FunctionResolution.Effects.nullResult
#print axioms JsProof.Test262.FunctionResolution.Effects.null_done
#print axioms JsProof.Test262.FunctionResolution.Effects.conditional
#print axioms JsProof.Test262.FunctionResolution.Effects.before
#print axioms JsProof.Test262.FunctionResolution.Effects.ordinary
#print axioms JsProof.Test262.FunctionResolution.Effects.uncaptured
#print axioms JsProof.Test262.FunctionResolution.Effects.scope
#print axioms JsProof.Test262.FunctionResolution.Effects.creates_global
#print axioms JsProof.Test262.FunctionResolution.Effects.catchValue
#print axioms JsProof.Test262.FunctionResolution.Effects.caught
#print axioms JsProof.Test262.FunctionResolution.Effects.complete
#print axioms JsProof.Test262.FunctionResolution.Effects.no_value
#print axioms JsProof.Test262.FunctionResolution.Binding.Record
#print axioms JsProof.Test262.FunctionResolution.Binding.initial
#print axioms JsProof.Test262.FunctionResolution.Binding.entered
#print axioms JsProof.Test262.FunctionResolution.Binding.instantiate
#print axioms JsProof.Test262.FunctionResolution.Binding.outer
#print axioms JsProof.Test262.FunctionResolution.Binding.lookup
#print axioms JsProof.Test262.FunctionResolution.Binding.call
#print axioms JsProof.Test262.FunctionResolution.Binding.remove
#print axioms JsProof.Test262.FunctionResolution.Binding.order
#print axioms JsProof.Test262.FunctionResolution.Binding.run
#print axioms JsProof.Test262.FunctionResolution.Binding.declaration
#print axioms JsProof.Test262.FunctionResolution.Binding.global_locked
#print axioms JsProof.Test262.FunctionResolution.Binding.local_only
#print axioms JsProof.Test262.FunctionResolution.Dormant.Body
#print axioms JsProof.Test262.FunctionResolution.Dormant.Store
#print axioms JsProof.Test262.FunctionResolution.Dormant.register
#print axioms JsProof.Test262.FunctionResolution.Dormant.install
#print axioms JsProof.Test262.FunctionResolution.Dormant.typeOf
#print axioms JsProof.Test262.FunctionResolution.Dormant.entries
#print axioms JsProof.Test262.FunctionResolution.Dormant.setupAll
#print axioms JsProof.Test262.FunctionResolution.Dormant.run
#print axioms JsProof.Test262.FunctionResolution.Dormant.nested
#print axioms JsProof.Test262.FunctionResolution.Dormant.uncalled
#print axioms JsProof.Test262.FunctionResolution.Mode
#print axioms JsProof.Test262.FunctionResolution.Program
#print axioms JsProof.Test262.FunctionResolution.Program.mode
#print axioms JsProof.Test262.FunctionResolution.sequence
#print axioms JsProof.Test262.FunctionResolution.execute
#print axioms JsProof.Test262.FunctionResolution.Program.actual
#print axioms JsProof.Test262.FunctionResolution.Program.required
#print axioms JsProof.Test262.FunctionResolution.check
#print axioms JsProof.Test262.FunctionResolution.normalized
#print axioms JsProof.Test262.FunctionResolution.runs
#print axioms JsProof.Test262.FunctionResolution.check_iff
#print axioms JsProof.Test262.FunctionResolution.Read.named
#print axioms JsProof.Test262.FunctionResolution.Read.call
#print axioms JsProof.Test262.FunctionResolution.Read.kind
#print axioms JsProof.Test262.FunctionResolution.Read.begin
#print axioms JsProof.Test262.FunctionResolution.Read.closing
#print axioms JsProof.Test262.FunctionResolution.Read.returnTokens
#print axioms JsProof.Test262.FunctionResolution.Read.invoke
#print axioms JsProof.Test262.FunctionResolution.Read.noFailure
#print axioms JsProof.Test262.FunctionResolution.Read.localNull
#print axioms JsProof.Test262.FunctionResolution.Read.self
#print axioms JsProof.Test262.FunctionResolution.Read.scopedX
#print axioms JsProof.Test262.FunctionResolution.Read.abrupt
#print axioms JsProof.Test262.FunctionResolution.Read.empty
#print axioms JsProof.Test262.FunctionResolution.Read.calls
#print axioms JsProof.Test262.FunctionResolution.Read.privateExpr
#print axioms JsProof.Test262.FunctionResolution.Read.textBody
#print axioms JsProof.Test262.FunctionResolution.Read.method
#print axioms JsProof.Test262.FunctionResolution.Read.deletion
#print axioms JsProof.Test262.FunctionResolution.Read.initialized
#print axioms JsProof.Test262.FunctionResolution.Read.expressions
#print axioms JsProof.Test262.FunctionResolution.Read.overwrite
#print axioms JsProof.Test262.FunctionResolution.Read.duplicate
#print axioms JsProof.Test262.FunctionResolution.Read.declaration
#print axioms JsProof.Test262.FunctionResolution.Read.last
#print axioms JsProof.Test262.FunctionResolution.Read.escaped
#print axioms JsProof.Test262.FunctionResolution.Read.bindings
#print axioms JsProof.Test262.FunctionResolution.Read.tag
#print axioms JsProof.Test262.FunctionResolution.Read.dormantOne
#print axioms JsProof.Test262.FunctionResolution.Read.dormant
#print axioms JsProof.Test262.FunctionResolution.Read.nested
#print axioms JsProof.Test262.FunctionResolution.lex
#print axioms JsProof.Test262.FunctionResolution.grammar
#print axioms JsProof.Test262.FunctionResolution.read
#print axioms JsProof.Test262.FunctionResolution.read_iff
#print axioms JsProof.Test262.FunctionResolution.Pass
#print axioms JsProof.Test262.FunctionResolution.pass
#print axioms JsProof.Test262.FunctionResolution.pass_both
#print axioms JsProof.Test262.FunctionResolution.replay
#print axioms JsProof.Test262.FunctionResolution.Pass.result
#print axioms JsProof.Test262.FunctionResolution.Pass.sloppy
#print axioms JsProof.Test262.FunctionResolution.Tests.selected
#print axioms JsProof.Test262.FunctionResolution.Tests.reject_first
#print axioms JsProof.Test262.FunctionResolution.Tests.extra
#print axioms JsProof.Test262.FunctionResolution.Tests.helper_exclusive
#print axioms JsProof.Test262.FunctionResolution.Tests.no_capture
#print axioms JsProof.Test262.FunctionResolution.Tests.individual
#print axioms JsProof.Test262.FunctionResolution.Tests.delete_not_strict
#print axioms JsProof.Test262.FunctionResolution.Tests.no_publication
#print axioms JsProof.Test262.FunctionResolution.Tests.early_only
#print axioms JsProof.Test262.FunctionResolution.Tests.wrong_throw
#print axioms JsProof.Test262.FunctionResolution.Tests.unpublished
#print axioms JsProof.Test262.FunctionResolution.Tests.no_dormant_number
#print axioms JsProof.Test262.FunctionResolution.Tests.two_names
#print axioms JsProof.Test262.FunctionResolution.Tests.preserved
