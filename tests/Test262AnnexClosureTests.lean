import Test262AnnexClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexClosure.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def functionText :=
  "function f(){initialBV=f;f=8;currentBV=f;return \"answer\";}"

def claims (name number : String) :=
  "assert.sameValue(initialBV(),'answer');assert.sameValue(currentBV," ++ number ++
  ");assert.sameValue(" ++ name ++ "(),'answer');"

def indirect (body tail : String) :=
  "var initialBV,currentBV;(0,eval)('if(false);else " ++ body ++ "');f();" ++ tail

def procedure (dest : String) :=
  "var initialBV,currentBV,varBinding;(function(){eval('switch(1){'+'default:" ++
  functionText ++ "}'+'varBinding=f;f();');}());" ++ claims dest "8"

theorem before_mutation :
    accepted (indirect functionText (claims "f" "8")) = true := by kernel_rfl
theorem after_return :
    accepted (procedure "varBinding") = true := by kernel_rfl

theorem direct_global :
    accepted ("var initialBV,currentBV;eval('{" ++ functionText ++ "}');f();" ++
      claims "f" "8") = true := by kernel_rfl
theorem stale :
    accepted (indirect functionText (claims "f" "7")) = false := by kernel_rfl
theorem unavailable :
    accepted (procedure "f") = false := by kernel_rfl
theorem consumed :
    accepted (indirect functionText (claims "initialBV" "8")) = false := by kernel_rfl
theorem wrong_order :
    accepted (indirect "function f(){f=8;initialBV=f;currentBV=f;return \"answer\";}"
      (claims "f" "8")) = false := by kernel_rfl
theorem missing_call :
    accepted (indirect functionText "assert.sameValue(currentBV,8);") = false := by kernel_rfl
theorem extra :
    accepted (procedure "varBinding" ++ "varBinding();") = false := by kernel_rfl
theorem strict_banned (src : String) : ¬Pass true src := no_strict src

end JsProof.Test262.AnnexClosure.Tests

#print axioms JsProof.Test262.AnnexClosure.Code
#print axioms JsProof.Test262.AnnexClosure.Closure
#print axioms JsProof.Test262.AnnexClosure.Closure.home
#print axioms JsProof.Test262.AnnexClosure.Closure.initial
#print axioms JsProof.Test262.AnnexClosure.Closure.self
#print axioms JsProof.Test262.AnnexClosure.Closure.realm
#print axioms JsProof.Test262.AnnexClosure.Closure.output
#print axioms JsProof.Test262.AnnexClosure.Closure.assigned
#print axioms JsProof.Test262.AnnexClosure.create
#print axioms JsProof.Test262.AnnexClosure.declarationPass
#print axioms JsProof.Test262.AnnexClosure.created
#print axioms JsProof.Test262.AnnexClosure.published_self
#print axioms JsProof.Test262.AnnexClosure.returnLiteral
#print axioms JsProof.Test262.AnnexClosure.globalAlias
#print axioms JsProof.Test262.AnnexClosure.capture
#print axioms JsProof.Test262.AnnexClosure.preserved
#print axioms JsProof.Test262.AnnexClosure.captured
#print axioms JsProof.Test262.AnnexClosure.recovered
#print axioms JsProof.Test262.AnnexClosure.permanent
#print axioms JsProof.Test262.AnnexClosure.alias
#print axioms JsProof.Test262.AnnexClosure.survives
#print axioms JsProof.Test262.AnnexClosure.different
#print axioms JsProof.Test262.AnnexClosure.Cells
#print axioms JsProof.Test262.AnnexClosure.descriptor
#print axioms JsProof.Test262.AnnexClosure.globals
#print axioms JsProof.Test262.AnnexClosure.firstWrite
#print axioms JsProof.Test262.AnnexClosure.replace
#print axioms JsProof.Test262.AnnexClosure.lastWrite
#print axioms JsProof.Test262.AnnexClosure.concrete_first
#print axioms JsProof.Test262.AnnexClosure.concrete_last
#print axioms JsProof.Test262.AnnexClosure.binding_separate
#print axioms JsProof.Test262.AnnexClosure.body
#print axioms JsProof.Test262.AnnexClosure.updated
#print axioms JsProof.Test262.AnnexClosure.body_post
#print axioms JsProof.Test262.AnnexClosure.invokes
#print axioms JsProof.Test262.AnnexClosure.Target
#print axioms JsProof.Test262.AnnexClosure.reference
#print axioms JsProof.Test262.AnnexClosure.environment
#print axioms JsProof.Test262.AnnexClosure.call
#print axioms JsProof.Test262.AnnexClosure.Called
#print axioms JsProof.Test262.AnnexClosure.call_iff
#print axioms JsProof.Test262.AnnexClosure.call_post
#print axioms JsProof.Test262.AnnexClosure.fresh
#print axioms JsProof.Test262.AnnexClosure.once
#print axioms JsProof.Test262.AnnexClosure.settled
#print axioms JsProof.Test262.AnnexClosure.first
#print axioms JsProof.Test262.AnnexClosure.via_snapshot
#print axioms JsProof.Test262.AnnexClosure.consumed
#print axioms JsProof.Test262.AnnexClosure.via_saved
#print axioms JsProof.Test262.AnnexClosure.called_result
#print axioms JsProof.Test262.AnnexClosure.Repeats
#print axioms JsProof.Test262.AnnexClosure.stable
#print axioms JsProof.Test262.AnnexClosure.twice
#print axioms JsProof.Test262.AnnexClosure.Repeats.unique
#print axioms JsProof.Test262.AnnexClosure.every_later
#print axioms JsProof.Test262.AnnexClosure.Program
#print axioms JsProof.Test262.AnnexClosure.check
#print axioms JsProof.Test262.AnnexClosure.Observed
#print axioms JsProof.Test262.AnnexClosure.check_iff
#print axioms JsProof.Test262.AnnexClosure.declaration
#print axioms JsProof.Test262.AnnexClosure.dummy
#print axioms JsProof.Test262.AnnexClosure.opening
#print axioms JsProof.Test262.AnnexClosure.closing
#print axioms JsProof.Test262.AnnexClosure.branchWith
#print axioms JsProof.Test262.AnnexClosure.branch
#print axioms JsProof.Test262.AnnexClosure.bodyRead
#print axioms JsProof.Test262.AnnexClosure.Caller
#print axioms JsProof.Test262.AnnexClosure.source
#print axioms JsProof.Test262.AnnexClosure.Caller.program
#print axioms JsProof.Test262.AnnexClosure.parse
#print axioms JsProof.Test262.AnnexClosure.Linked
#print axioms JsProof.Test262.AnnexClosure.linked
#print axioms JsProof.Test262.AnnexClosure.lex
#print axioms JsProof.Test262.AnnexClosure.Pass
#print axioms JsProof.Test262.AnnexClosure.pass_sloppy
#print axioms JsProof.Test262.AnnexClosure.replay
#print axioms JsProof.Test262.AnnexClosure.no_strict
#print axioms JsProof.Test262.AnnexClosure.Pass.argument
#print axioms JsProof.Test262.AnnexClosure.Tests.before_mutation
#print axioms JsProof.Test262.AnnexClosure.Tests.after_return
#print axioms JsProof.Test262.AnnexClosure.Tests.direct_global
#print axioms JsProof.Test262.AnnexClosure.Tests.stale
#print axioms JsProof.Test262.AnnexClosure.Tests.unavailable
#print axioms JsProof.Test262.AnnexClosure.Tests.consumed
#print axioms JsProof.Test262.AnnexClosure.Tests.wrong_order
#print axioms JsProof.Test262.AnnexClosure.Tests.missing_call
#print axioms JsProof.Test262.AnnexClosure.Tests.extra
#print axioms JsProof.Test262.AnnexClosure.Tests.strict_banned
