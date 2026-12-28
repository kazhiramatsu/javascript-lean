import Test262BlockBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockBindings.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


theorem throughCells :
    accepts ("function fn(a){var b=1;{let x=a+1;function f(){assert.sameValue(x,8);}"
      ++ "f();}assert.sameValue(a,7);}fn(7);") = true := by kernel_rfl

theorem restoredCatch :
    accepts ("function fn(a){try{throw 'hi';}catch(a){a=6;assert.sameValue(a,6);}"
      ++ "assert.sameValue(a,7);}fn(7);") = true := by kernel_rfl

theorem mutationStayedInside :
    accepts ("function fn(a){try{throw 9;}catch(a){a=4;assert.sameValue(a,4);}"
      ++ "assert.sameValue(a,4);}fn(6);") = false := by kernel_rfl

theorem parameterDefaults :
    accepts ("function fn(a){(function(a,b){assert.sameValue(b,undefined);"
      ++ "a=4;assert.sameValue(a,4);})(8);assert.sameValue(a,6);}fn(6);") = true := by kernel_rfl

theorem hoistedButNotSet :
    accepts ("function fn(){assert.sameValue(u,undefined);{var u=4;}"
      ++ "assert.sameValue(u,4);}fn();") = true := by kernel_rfl

theorem tdz :
    accepts ("function fn(a){{assert.sameValue(a,5);let a=1;}}fn(5);") = false := by kernel_rfl

theorem noSecondDecl :
    accepts ("function fn(){let a=1;{var a=2;}assert.sameValue(a,2);}fn();") = false := by kernel_rfl

theorem noSecondParameter :
    accepts ("function fn(a,a){assert.sameValue(a,2);}fn(1,2);") = false := by kernel_rfl

theorem assignConstant :
    accepts ("function fn(){const x=1;x=1;assert.sameValue(x,1);}fn();") = false := by kernel_rfl

theorem returnSum :
    accepts ("function fn(){const x=4;{let y=6;return x+y;}}"
      ++ "assert.sameValue(fn(),10);") = true := by kernel_rfl

theorem badReturnSum :
    accepts ("function fn(){const x=4;{let y=6;return x+y;}}"
      ++ "assert.sameValue(fn(),11);") = false := by kernel_rfl

theorem shortCircuit :
    accepts ("function fn(a){return a;assert.sameValue(a,2);}"
      ++ "assert.sameValue(fn(2),2);") = false := by kernel_rfl

theorem returnNewline :
    accepts ("function fn(){return\n10;}assert.sameValue(fn(),10);") = false := by kernel_rfl

theorem throwNewline :
    accepts ("try{throw\n1;}catch(a){assert.sameValue(a,1);}") = false := by kernel_rfl

theorem noInvocation :
    accepts ("function fn(){var a=3;{function f(){assert.sameValue(a,3);}}}fn();") = false := by kernel_rfl

theorem noDynamicClosure :
    accepts ("function fn(){var a=3;{function f(){eval('');assert.sameValue(a,3);}f();}}fn();") = false := by kernel_rfl

theorem ignoreSuffix :
    accepts "function fn(){return 9;}assert.sameValue(fn(),9);x();" = false := by kernel_rfl


end JsProof.Test262.BlockBindings.Tests

#print axioms JsProof.Test262.BlockBindings.Binder
#print axioms JsProof.Test262.BlockBindings.Binder.decl
#print axioms JsProof.Test262.BlockBindings.Literal
#print axioms JsProof.Test262.BlockBindings.Literal.val
#print axioms JsProof.Test262.BlockBindings.Atom
#print axioms JsProof.Test262.BlockBindings.Expr
#print axioms JsProof.Test262.BlockBindings.Event
#print axioms JsProof.Test262.BlockBindings.Closure
#print axioms JsProof.Test262.BlockBindings.State
#print axioms JsProof.Test262.BlockBindings.State.push
#print axioms JsProof.Test262.BlockBindings.State.openBlock
#print axioms JsProof.Test262.BlockBindings.restore
#print axioms JsProof.Test262.BlockBindings.restored
#print axioms JsProof.Test262.BlockBindings.next_block
#print axioms JsProof.Test262.BlockBindings.State.site
#print axioms JsProof.Test262.BlockBindings.State.load
#print axioms JsProof.Test262.BlockBindings.State.init
#print axioms JsProof.Test262.BlockBindings.State.store
#print axioms JsProof.Test262.BlockBindings.State.compare
#print axioms JsProof.Test262.BlockBindings.Atom.eval
#print axioms JsProof.Test262.BlockBindings.Expr.eval
#print axioms JsProof.Test262.BlockBindings.bindValue
#print axioms JsProof.Test262.BlockBindings.newly_bound
#print axioms JsProof.Test262.BlockBindings.initialized
#print axioms JsProof.Test262.BlockBindings.visible
#print axioms JsProof.Test262.BlockBindings.retained
#print axioms JsProof.Test262.BlockBindings.constant
#print axioms JsProof.Test262.BlockBindings.compared
#print axioms JsProof.Test262.BlockBindings.State.saveFunction
#print axioms JsProof.Test262.BlockBindings.behind
#print axioms JsProof.Test262.BlockBindings.State.copy
#print axioms JsProof.Test262.BlockBindings.State.capture
#print axioms JsProof.Test262.BlockBindings.saved
#print axioms JsProof.Test262.BlockBindings.captured
#print axioms JsProof.Test262.BlockBindings.strict_copy
#print axioms JsProof.Test262.BlockBindings.sloppy_copy
#print axioms JsProof.Test262.BlockBindings.Exit
#print axioms JsProof.Test262.BlockBindings.Exit.isNormal
#print axioms JsProof.Test262.BlockBindings.Exit.error
#print axioms JsProof.Test262.BlockBindings.Exit.update
#print axioms JsProof.Test262.BlockBindings.Op
#print axioms JsProof.Test262.BlockBindings.primitive
#print axioms JsProof.Test262.BlockBindings.Cmd
#print axioms JsProof.Test262.BlockBindings.catcher
#print axioms JsProof.Test262.BlockBindings.run
#print axioms JsProof.Test262.BlockBindings.Exec
#print axioms JsProof.Test262.BlockBindings.exec_sound
#print axioms JsProof.Test262.BlockBindings.Exec.run_eq
#print axioms JsProof.Test262.BlockBindings.run_iff
#print axioms JsProof.Test262.BlockBindings.Exec.deterministic
#print axioms JsProof.Test262.BlockBindings.Stable
#print axioms JsProof.Test262.BlockBindings.Stable.refl
#print axioms JsProof.Test262.BlockBindings.Stable.trans
#print axioms JsProof.Test262.BlockBindings.init_frame
#print axioms JsProof.Test262.BlockBindings.write_frame
#print axioms JsProof.Test262.BlockBindings.copied_frame
#print axioms JsProof.Test262.BlockBindings.primitive_frame
#print axioms JsProof.Test262.BlockBindings.open_mode
#print axioms JsProof.Test262.BlockBindings.Exec.frame
#print axioms JsProof.Test262.BlockBindings.Exec.scope_supply
#print axioms JsProof.Test262.BlockBindings.thrown_restored
#print axioms JsProof.Test262.BlockBindings.handler_entry
#print axioms JsProof.Test262.BlockBindings.literal
#print axioms JsProof.Test262.BlockBindings.noneCmd
#print axioms JsProof.Test262.BlockBindings.sequence
#print axioms JsProof.Test262.BlockBindings.Plan
#print axioms JsProof.Test262.BlockBindings.Plan.append
#print axioms JsProof.Test262.BlockBindings.distinct
#print axioms JsProof.Test262.BlockBindings.Plan.valid
#print axioms JsProof.Test262.BlockBindings.Plan.block
#print axioms JsProof.Test262.BlockBindings.Plan.wrap
#print axioms JsProof.Test262.BlockBindings.initParameters
#print axioms JsProof.Test262.BlockBindings.activate
#print axioms JsProof.Test262.BlockBindings.Program
#print axioms JsProof.Test262.BlockBindings.Program.varNames
#print axioms JsProof.Test262.BlockBindings.Program.compile
#print axioms JsProof.Test262.BlockBindings.Program.count
#print axioms JsProof.Test262.BlockBindings.both_routes
#print axioms JsProof.Test262.BlockBindings.same_route
#print axioms JsProof.Test262.BlockBindings.hoisted
#print axioms JsProof.Test262.BlockBindings.lex
#print axioms JsProof.Test262.BlockBindings.Read.name
#print axioms JsProof.Test262.BlockBindings.Read.value
#print axioms JsProof.Test262.BlockBindings.Read.atom
#print axioms JsProof.Test262.BlockBindings.Read.expr
#print axioms JsProof.Test262.BlockBindings.Read.items
#print axioms JsProof.Test262.BlockBindings.Read.params
#print axioms JsProof.Test262.BlockBindings.Read.args
#print axioms JsProof.Test262.BlockBindings.Read.assertion
#print axioms JsProof.Test262.BlockBindings.Read.declare
#print axioms JsProof.Test262.BlockBindings.Read.assignment
#print axioms JsProof.Test262.BlockBindings.Read.returning
#print axioms JsProof.Test262.BlockBindings.Read.block
#print axioms JsProof.Test262.BlockBindings.Read.handler
#print axioms JsProof.Test262.BlockBindings.Read.iife
#print axioms JsProof.Test262.BlockBindings.Read.probes
#print axioms JsProof.Test262.BlockBindings.Read.nested
#print axioms JsProof.Test262.BlockBindings.Read.item
#print axioms JsProof.Test262.BlockBindings.Read.contents
#print axioms JsProof.Test262.BlockBindings.Read.call
#print axioms JsProof.Test262.BlockBindings.Read.function
#print axioms JsProof.Test262.BlockBindings.Read.script
#print axioms JsProof.Test262.BlockBindings.parse
#print axioms JsProof.Test262.BlockBindings.parse_iff
#print axioms JsProof.Test262.BlockBindings.tests
#print axioms JsProof.Test262.BlockBindings.calls
#print axioms JsProof.Test262.BlockBindings.response
#print axioms JsProof.Test262.BlockBindings.initial
#print axioms JsProof.Test262.BlockBindings.inspect
#print axioms JsProof.Test262.BlockBindings.Trace
#print axioms JsProof.Test262.BlockBindings.Effects
#print axioms JsProof.Test262.BlockBindings.inspect_iff
#print axioms JsProof.Test262.BlockBindings.Trace.restored
#print axioms JsProof.Test262.BlockBindings.Trace.returned
#print axioms JsProof.Test262.BlockBindings.check
#print axioms JsProof.Test262.BlockBindings.check_iff
#print axioms JsProof.Test262.BlockBindings.Pass
#print axioms JsProof.Test262.BlockBindings.pass_both
#print axioms JsProof.Test262.BlockBindings.replay
#print axioms JsProof.Test262.BlockBindings.Pass.effects
#print axioms JsProof.Test262.BlockBindings.Tests.throughCells
#print axioms JsProof.Test262.BlockBindings.Tests.restoredCatch
#print axioms JsProof.Test262.BlockBindings.Tests.mutationStayedInside
#print axioms JsProof.Test262.BlockBindings.Tests.parameterDefaults
#print axioms JsProof.Test262.BlockBindings.Tests.hoistedButNotSet
#print axioms JsProof.Test262.BlockBindings.Tests.tdz
#print axioms JsProof.Test262.BlockBindings.Tests.noSecondDecl
#print axioms JsProof.Test262.BlockBindings.Tests.noSecondParameter
#print axioms JsProof.Test262.BlockBindings.Tests.assignConstant
#print axioms JsProof.Test262.BlockBindings.Tests.returnSum
#print axioms JsProof.Test262.BlockBindings.Tests.badReturnSum
#print axioms JsProof.Test262.BlockBindings.Tests.shortCircuit
#print axioms JsProof.Test262.BlockBindings.Tests.returnNewline
#print axioms JsProof.Test262.BlockBindings.Tests.throwNewline
#print axioms JsProof.Test262.BlockBindings.Tests.noInvocation
#print axioms JsProof.Test262.BlockBindings.Tests.noDynamicClosure
#print axioms JsProof.Test262.BlockBindings.Tests.ignoreSuffix
