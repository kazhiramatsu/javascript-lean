import Test262CallMember
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallMember.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def introCode := "var fooCalled=false;var foo=function(){fooCalled=true;}\nvar o={};"
def block (s : String) := "assert.throws(TypeError,function(){" ++ s ++
  "throw new Test262Error('unreachable');});"
def same (s : String) := "assert.sameValue(fooCalled," ++ s ++ ");"
def access := "Object.defineProperty(o,'bar',{get:function(){this.barGetter=true;return 7;},set:function(x){this.barSetter=true;}});"
def doneCode := "assert.sameValue(o.barGetter,true);assert.sameValue(o.barSetter,undefined);"

theorem getterFirst : test (introCode ++ access ++ block "o.bar(foo());" ++ same "true" ++ doneCode) = true :=
  by kernel_rfl
theorem direct : test (introCode ++ block "eval('o.bar(foo());');" ++ same "true") = true :=
  by kernel_rfl
theorem early : test (introCode ++ block "o.bar.gar(foo());" ++ same "false") = true :=
  by kernel_rfl

theorem changed : test (introCode ++ block "o.bar.gar(foo());" ++ same "true") = false :=
  by kernel_rfl
theorem computed : test ("var o={};" ++ access ++ block "o.foo(o['bar']);" ++ doneCode) = true :=
  by kernel_rfl
theorem extra : test (introCode ++ block "eval('o.bar(foo());o.bar(foo());');" ++ same "true") = false :=
  by kernel_rfl
theorem strict : test (introCode ++ block "this.bar(foo());" ++ same "true") = false :=
  by kernel_rfl
theorem interrupted : test (introCode ++ "assert.throws(TypeError,function(){o.bar(foo());throw\nnew Test262Error('x');});" ++ same "true") = false :=
  by kernel_rfl
theorem mismatched : test (introCode ++ block "o.bar(foo());" ++ same "false") = false :=
  by kernel_rfl
theorem detached : test ("var fooCalled=false;var foo=function(){fooCalled=true;} var o={};" ++ block "o.bar(foo());" ++ same "true") = false :=
  by kernel_rfl
theorem thisSubstitution :
    succeeds false ⟨some .decl,false,none,none,⟨.outer,.foo⟩,some true,none⟩ = true :=
  by kernel_rfl

end JsProof.Test262.CallMember.Tests

#print axioms JsProof.Objects.CallSequence.Target
#print axioms JsProof.Objects.CallSequence.Action
#print axioms JsProof.Objects.CallSequence.Argument
#print axioms JsProof.Objects.CallSequence.single
#print axioms JsProof.Objects.CallSequence.reference
#print axioms JsProof.Objects.CallSequence.member
#print axioms JsProof.Objects.CallSequence.collect
#print axioms JsProof.Objects.CallSequence.Collected
#print axioms JsProof.Objects.CallSequence.collect_iff
#print axioms JsProof.Objects.CallSequence.extend
#print axioms JsProof.Objects.CallSequence.thrown_skips
#print axioms JsProof.Objects.CallSequence.error_skips
#print axioms JsProof.Objects.CallSequence.dispatch
#print axioms JsProof.Objects.CallSequence.Dispatched
#print axioms JsProof.Objects.CallSequence.dispatch_iff
#print axioms JsProof.Objects.CallSequence.deterministic
#print axioms JsProof.Objects.CallSequence.invalid
#print axioms JsProof.Objects.CallSequence.earlier
#print axioms JsProof.Objects.CallSequence.evaluationStops
#print axioms JsProof.Objects.CallSequence.receiver
#print axioms JsProof.Objects.CallSequence.absent
#print axioms JsProof.Test262.CallMember.V
#print axioms JsProof.Test262.CallMember.Tokens
#print axioms JsProof.Test262.CallMember.lex
#print axioms JsProof.Test262.CallMember.Definition
#print axioms JsProof.Test262.CallMember.Site
#print axioms JsProof.Test262.CallMember.Input
#print axioms JsProof.Test262.CallMember.Request
#print axioms JsProof.Test262.CallMember.Program
#print axioms JsProof.Test262.CallMember.Read.target
#print axioms JsProof.Test262.CallMember.Read.arg
#print axioms JsProof.Test262.CallMember.Read.request
#print axioms JsProof.Test262.CallMember.Read.source
#print axioms JsProof.Test262.CallMember.Read.asciiOnly
#print axioms JsProof.Test262.CallMember.Read.compiled
#print axioms JsProof.Test262.CallMember.Read.statement
#print axioms JsProof.Test262.CallMember.Read.direct
#print axioms JsProof.Test262.CallMember.Read.separator
#print axioms JsProof.Test262.CallMember.Read.foo
#print axioms JsProof.Test262.CallMember.Read.setup
#print axioms JsProof.Test262.CallMember.Read.expected
#print axioms JsProof.Test262.CallMember.Read.mark
#print axioms JsProof.Test262.CallMember.Read.callback
#print axioms JsProof.Test262.CallMember.Read.program
#print axioms JsProof.Test262.CallMember.parse
#print axioms JsProof.Test262.CallMember.Event
#print axioms JsProof.Test262.CallMember.Memory
#print axioms JsProof.Test262.CallMember.Store
#print axioms JsProof.Test262.CallMember.bit
#print axioms JsProof.Test262.CallMember.initial
#print axioms JsProof.Test262.CallMember.log
#print axioms JsProof.Test262.CallMember.global
#print axioms JsProof.Test262.CallMember.allocateFoo
#print axioms JsProof.Test262.CallMember.allocateObject
#print axioms JsProof.Test262.CallMember.install
#print axioms JsProof.Test262.CallMember.prepare
#print axioms JsProof.Test262.CallMember.invalid
#print axioms JsProof.Test262.CallMember.blocked
#print axioms JsProof.Test262.CallMember.update
#print axioms JsProof.Test262.CallMember.updated
#print axioms JsProof.Test262.CallMember.hook
#print axioms JsProof.Test262.CallMember.hooks
#print axioms JsProof.Test262.CallMember.get
#print axioms JsProof.Test262.CallMember.read
#print axioms JsProof.Test262.CallMember.getter
#print axioms JsProof.Test262.CallMember.call
#print axioms JsProof.Test262.CallMember.ops
#print axioms JsProof.Test262.CallMember.entered
#print axioms JsProof.Test262.CallMember.objectAddress
#print axioms JsProof.Test262.CallMember.target
#print axioms JsProof.Test262.CallMember.foo
#print axioms JsProof.Test262.CallMember.evaluate
#print axioms JsProof.Test262.CallMember.evaluateCall
#print axioms JsProof.Test262.CallMember.selected
#print axioms JsProof.Test262.CallMember.sameOperand
#print axioms JsProof.Test262.CallMember.missingBase
#print axioms JsProof.Test262.CallMember.afterArgument
#print axioms JsProof.Test262.CallMember.start
#print axioms JsProof.Test262.CallMember.directSource
#print axioms JsProof.Test262.CallMember.access
#print axioms JsProof.Test262.CallMember.argEvents
#print axioms JsProof.Test262.CallMember.expected
#print axioms JsProof.Test262.CallMember.actual
#print axioms JsProof.Test262.CallMember.dataRead
#print axioms JsProof.Test262.CallMember.value
#print axioms JsProof.Test262.CallMember.probes
#print axioms JsProof.Test262.CallMember.post
#print axioms JsProof.Test262.CallMember.run
#print axioms JsProof.Test262.CallMember.Runs
#print axioms JsProof.Test262.CallMember.run_iff
#print axioms JsProof.Test262.CallMember.dispatchResult
#print axioms JsProof.Test262.CallMember.nested
#print axioms JsProof.Test262.CallMember.ordered
#print axioms JsProof.Test262.CallMember.succeeds
#print axioms JsProof.Test262.CallMember.check
#print axioms JsProof.Test262.CallMember.Effects
#print axioms JsProof.Test262.CallMember.succeeds_iff
#print axioms JsProof.Test262.CallMember.check_iff
#print axioms JsProof.Test262.CallMember.Pass
#print axioms JsProof.Test262.CallMember.pass_both
#print axioms JsProof.Test262.CallMember.pass_sloppy
#print axioms JsProof.Test262.CallMember.replay
#print axioms JsProof.Test262.CallMember.inner
#print axioms JsProof.Test262.CallMember.onlySloppy
#print axioms JsProof.Test262.CallMember.Tests.getterFirst
#print axioms JsProof.Test262.CallMember.Tests.direct
#print axioms JsProof.Test262.CallMember.Tests.early
#print axioms JsProof.Test262.CallMember.Tests.changed
#print axioms JsProof.Test262.CallMember.Tests.computed
#print axioms JsProof.Test262.CallMember.Tests.extra
#print axioms JsProof.Test262.CallMember.Tests.strict
#print axioms JsProof.Test262.CallMember.Tests.interrupted
#print axioms JsProof.Test262.CallMember.Tests.mismatched
#print axioms JsProof.Test262.CallMember.Tests.detached
#print axioms JsProof.Test262.CallMember.Tests.thisSubstitution
