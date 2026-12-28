import Test262CallArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.CallArguments.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def restoredSample (w : String) :=
  "function __func(__arg){__arg=9;delete arguments[0];" ++
  "if(arguments[0]!==undefined){throw new Test262Error('live');}" ++
  "arguments[0]='x';if(arguments[0]!=='x'){throw new Test262Error('lost');}return __arg;}" ++
  "if(__func(5)!==" ++ w ++ "){throw new Test262Error('relinked'+__func(5));}"

theorem distinct : accepted .both (restoredSample "9") = true := by kernel_rfl
theorem stale_argument : accepted .both (restoredSample "5") = false := by kernel_rfl

def shortCircuit (between : String) :=
  "function __func(){var was_del=false;for(var i=0;i<arguments.length;i" ++
  between ++ "++)was_del=was_del||delete arguments[i];return was_del;}" ++
  "if(!__func('q','r',6,7)){throw new Test262Error('all');}"

theorem logical_or : accepted .both (shortCircuit " ") = true := by kernel_rfl
theorem restricted : accepted .both (shortCircuit "/*\n*/") = false := by kernel_rfl

def capturedSample (name : String) :=
  "var args;function f(x=args=arguments){let arguments;}f();" ++
  "assert.sameValue(typeof " ++ name ++ ",'object');assert.sameValue(args.length,0);"

theorem defaults : accepted .sloppy (capturedSample "args") = true := by kernel_rfl
theorem defaults_scope : accepted .sloppy (capturedSample "arguments") = false := by kernel_rfl
theorem wrong_mode : accepted .both (capturedSample "args") = false := by kernel_rfl

theorem nb_space : piece true (Char.ofNat 194) [Char.ofNat 160] = some (.space true,[]) :=
  by kernel_rfl

theorem empty_call : accepted .sloppy "function foo(a,a,){}" = true := by kernel_rfl
theorem duplicate_strict : accepted .both "function foo(a,a,){}" = false := by kernel_rfl
theorem comma_hole : accepted .sloppy "function foo(a,,a){}" = false := by kernel_rfl
theorem no_eval : accepted .sloppy "function eval(){} eval('x');" = false := by kernel_rfl

theorem first_index : check (.dropped 3 none (some ([65],[66])) 3) = false := by kernel_rfl
theorem actual_arity :
    check (.length true [] [] [] 0 1 3 5 none) = false := by kernel_rfl
theorem no_calls : check (.parameterEval 0) = false := by kernel_rfl


end JsProof.Test262.CallArguments.Tests

#print axioms JsProof.Test262.CallArguments.Store
#print axioms JsProof.Test262.CallArguments.inaccessible
#print axioms JsProof.Test262.CallArguments.bag
#print axioms JsProof.Test262.CallArguments.make
#print axioms JsProof.Test262.CallArguments.callee
#print axioms JsProof.Test262.CallArguments.iterator
#print axioms JsProof.Test262.CallArguments.count_own
#print axioms JsProof.Test262.CallArguments.readKey
#print axioms JsProof.Test262.CallArguments.count
#print axioms JsProof.Test262.CallArguments.readAt
#print axioms JsProof.Test262.CallArguments.sync
#print axioms JsProof.Test262.CallArguments.State
#print axioms JsProof.Test262.CallArguments.start
#print axioms JsProof.Test262.CallArguments.assign
#print axioms JsProof.Test262.CallArguments.erase
#print axioms JsProof.Test262.CallArguments.recreate
#print axioms JsProof.Test262.CallArguments.entry
#print axioms JsProof.Test262.CallArguments.parameter_write
#print axioms JsProof.Test262.CallArguments.count_actual
#print axioms JsProof.Test262.CallArguments.locked
#print axioms JsProof.Test262.CallArguments.gone
#print axioms JsProof.Test262.CallArguments.unlink
#print axioms JsProof.Test262.CallArguments.independent
#print axioms JsProof.Test262.CallArguments.restored
#print axioms JsProof.Test262.CallArguments.Loop.Progress
#print axioms JsProof.Test262.CallArguments.Loop.visit
#print axioms JsProof.Test262.CallArguments.Loop.walk
#print axioms JsProof.Test262.CallArguments.Loop.run
#print axioms JsProof.Test262.CallArguments.Loop.admitted
#print axioms JsProof.Test262.CallArguments.Loop.next
#print axioms JsProof.Test262.CallArguments.Loop.stop
#print axioms JsProof.Test262.CallArguments.Loop.skip_rest
#print axioms JsProof.Test262.CallArguments.Loop.checked
#print axioms JsProof.Test262.CallArguments.Loop.input
#print axioms JsProof.Test262.CallArguments.Loop.removed
#print axioms JsProof.Test262.CallArguments.Loop.first
#print axioms JsProof.Test262.CallArguments.Loop.every
#print axioms JsProof.Test262.CallArguments.BindingScope.Context
#print axioms JsProof.Test262.CallArguments.BindingScope.Context.needed
#print axioms JsProof.Test262.CallArguments.BindingScope.Context.unmapped
#print axioms JsProof.Test262.CallArguments.BindingScope.Activation
#print axioms JsProof.Test262.CallArguments.BindingScope.install
#print axioms JsProof.Test262.CallArguments.BindingScope.removeBinding
#print axioms JsProof.Test262.CallArguments.BindingScope.descriptor
#print axioms JsProof.Test262.CallArguments.BindingScope.permanent
#print axioms JsProof.Test262.CallArguments.BindingScope.parameter
#print axioms JsProof.Test262.CallArguments.BindingScope.body_only
#print axioms JsProof.Test262.CallArguments.BindingScope.before_body
#print axioms JsProof.Test262.CallArguments.BindingScope.Captured
#print axioms JsProof.Test262.CallArguments.BindingScope.initializeDefault
#print axioms JsProof.Test262.CallArguments.BindingScope.saved
#print axioms JsProof.Test262.CallArguments.BindingScope.snapshot
#print axioms JsProof.Test262.CallArguments.BindingScope.prior
#print axioms JsProof.Test262.CallArguments.BindingScope.ordinary
#print axioms JsProof.Test262.CallArguments.BindingScope.formal
#print axioms JsProof.Test262.CallArguments.BindingScope.overwrite
#print axioms JsProof.Test262.CallArguments.BindingScope.timing
#print axioms JsProof.Test262.CallArguments.BindingScope.shadow
#print axioms JsProof.Test262.CallArguments.Names.Definition
#print axioms JsProof.Test262.CallArguments.Names.name
#print axioms JsProof.Test262.CallArguments.Names.formal
#print axioms JsProof.Test262.CallArguments.Names.global
#print axioms JsProof.Test262.CallArguments.Names.realm
#print axioms JsProof.Test262.CallArguments.Names.declare
#print axioms JsProof.Test262.CallArguments.Names.observe
#print axioms JsProof.Test262.CallArguments.Names.actual
#print axioms JsProof.Test262.CallArguments.Names.replacement
#print axioms JsProof.Test262.CallArguments.Names.paramCall
#print axioms JsProof.Test262.CallArguments.Names.live
#print axioms JsProof.Test262.CallArguments.Names.add
#print axioms JsProof.Test262.CallArguments.Names.built
#print axioms JsProof.Test262.CallArguments.Names.emptyCalls
#print axioms JsProof.Test262.CallArguments.Names.separates
#print axioms JsProof.Test262.CallArguments.Mode
#print axioms JsProof.Test262.CallArguments.Program
#print axioms JsProof.Test262.CallArguments.Program.mode
#print axioms JsProof.Test262.CallArguments.deleteBinding
#print axioms JsProof.Test262.CallArguments.loop
#print axioms JsProof.Test262.CallArguments.update
#print axioms JsProof.Test262.CallArguments.after
#print axioms JsProof.Test262.CallArguments.dropIndex
#print axioms JsProof.Test262.CallArguments.readLength
#print axioms JsProof.Test262.CallArguments.arguments_length
#print axioms JsProof.Test262.CallArguments.lengths
#print axioms JsProof.Test262.CallArguments.noText
#print axioms JsProof.Test262.CallArguments.execute
#print axioms JsProof.Test262.CallArguments.restoredValues
#print axioms JsProof.Test262.CallArguments.lengthChecks
#print axioms JsProof.Test262.CallArguments.Program.actual
#print axioms JsProof.Test262.CallArguments.Program.required
#print axioms JsProof.Test262.CallArguments.loop_ok
#print axioms JsProof.Test262.CallArguments.restore_ok
#print axioms JsProof.Test262.CallArguments.check_length
#print axioms JsProof.Test262.CallArguments.check
#print axioms JsProof.Test262.CallArguments.normalized
#print axioms JsProof.Test262.CallArguments.runs
#print axioms JsProof.Test262.CallArguments.check_iff
#print axioms JsProof.Test262.CallArguments.piece
#print axioms JsProof.Test262.CallArguments.scan
#print axioms JsProof.Test262.CallArguments.lex
#print axioms JsProof.Test262.CallArguments.Read.ret
#print axioms JsProof.Test262.CallArguments.Read.start
#print axioms JsProof.Test262.CallArguments.Read.call
#print axioms JsProof.Test262.CallArguments.Read.observed
#print axioms JsProof.Test262.CallArguments.Read.condition
#print axioms JsProof.Test262.CallArguments.Read.deletion
#print axioms JsProof.Test262.CallArguments.Read.zero
#print axioms JsProof.Test262.CallArguments.Read.dropIndex
#print axioms JsProof.Test262.CallArguments.Read.formal
#print axioms JsProof.Test262.CallArguments.Read.answer
#print axioms JsProof.Test262.CallArguments.Read.decl
#print axioms JsProof.Test262.CallArguments.Read.written
#print axioms JsProof.Test262.CallArguments.Read.shadow
#print axioms JsProof.Test262.CallArguments.Read.length
#print axioms JsProof.Test262.CallArguments.Read.snapshot
#print axioms JsProof.Test262.CallArguments.Read.evalParam
#print axioms JsProof.Test262.CallArguments.Read.noBody
#print axioms JsProof.Test262.CallArguments.Read.emptyCall
#print axioms JsProof.Test262.CallArguments.Read.spacing
#print axioms JsProof.Test262.CallArguments.grammar
#print axioms JsProof.Test262.CallArguments.read
#print axioms JsProof.Test262.CallArguments.read_iff
#print axioms JsProof.Test262.CallArguments.Pass
#print axioms JsProof.Test262.CallArguments.pass
#print axioms JsProof.Test262.CallArguments.pass_both
#print axioms JsProof.Test262.CallArguments.replay
#print axioms JsProof.Test262.CallArguments.Pass.result
#print axioms JsProof.Test262.CallArguments.Pass.sloppy
#print axioms JsProof.Test262.CallArguments.Tests.distinct
#print axioms JsProof.Test262.CallArguments.Tests.stale_argument
#print axioms JsProof.Test262.CallArguments.Tests.logical_or
#print axioms JsProof.Test262.CallArguments.Tests.restricted
#print axioms JsProof.Test262.CallArguments.Tests.defaults
#print axioms JsProof.Test262.CallArguments.Tests.defaults_scope
#print axioms JsProof.Test262.CallArguments.Tests.wrong_mode
#print axioms JsProof.Test262.CallArguments.Tests.nb_space
#print axioms JsProof.Test262.CallArguments.Tests.empty_call
#print axioms JsProof.Test262.CallArguments.Tests.duplicate_strict
#print axioms JsProof.Test262.CallArguments.Tests.comma_hole
#print axioms JsProof.Test262.CallArguments.Tests.no_eval
#print axioms JsProof.Test262.CallArguments.Tests.first_index
#print axioms JsProof.Test262.CallArguments.Tests.actual_arity
#print axioms JsProof.Test262.CallArguments.Tests.no_calls
