import Test262JumpBlock
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpBlock.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def finishDo :=
  "function IN_DO_FUNC(){}}while(0);" ++
  "LABEL_ANOTHER_LOOP:do{;}while(0);function OUT_FUNC(){}"

def trial (expected : String) :=
  "LABEL_OUT:var x=0,y=0;LABEL_DO_LOOP:do{LABEL_IN:x=4;" ++
  "break;LABEL_IN_2:var y=9;" ++ finishDo ++
  "if((x!==4)&&(y!==" ++ expected ++ ")){throw new Test262Error('a'+x+'b'+y);}"

def nested (target expected : String) :=
  "LABEL_OUT:var x=0,y=0,xx=0,yy=0;(function(){" ++
  "LABEL_DO_LOOP:do{LABEL_IN:x++;if(x===3)return;" ++
  "LABEL_NESTED_LOOP:do{LABEL_IN_NESTED:xx++;if(xx===4)return;" ++
  "break " ++ target ++ ";LABEL_IN_NESTED_2:yy++;}while(0);" ++
  "LABEL_IN_2:y++;" ++ finishDo ++ "})();" ++
  "if((x!==1)&&(y!==" ++ expected ++ ")&&(xx!==1)&(yy!==0))" ++
  "{throw new Test262Error('a'+x+'b'+y+'c'+xx+'d'+yy);}"

theorem global_exit : accepted (trial "0") = true := by kernel_rfl

theorem bound : accepted (nested innerName "1") = true := by kernel_rfl

theorem through : accepted (nested outerName "0") = true := by kernel_rfl

theorem wrong_count : accepted (nested outerName "1") = false := by kernel_rfl

theorem blind : accepted (trial "7") = false := by kernel_rfl

theorem weak_guard :
    test false ⟨4,0,0,0⟩ ⟨4,7,0,0⟩ = ⟨false,[.x]⟩ := by kernel_rfl

theorem last_both :
    test true ⟨1,0,1,0⟩ ⟨3,2,1,0⟩ = ⟨false,[.x,.y,.xx,.yy]⟩ := by kernel_rfl

theorem missing : accepted (nested "absent" "0") = false := by kernel_rfl

theorem line_break : accepted (nested ("\n" ++ outerName) "0") = false := by kernel_rfl

theorem outside : accepted (trial "0" ++ "y=1;") = false := by kernel_rfl

theorem legacy_global :
    (projected true (.global 4 9)).scope.global.own (GeneratorMeta.key "IN_DO_FUNC") =
      some (.data .undef true true false) := by kernel_rfl

theorem lexical_global :
    (projected false (.global 4 9)).scope.global.own (GeneratorMeta.key "IN_DO_FUNC") =
      none := by kernel_rfl

theorem lexical_local :
    (projected true (.called 4 (some ⟨2,true⟩))).scope.global.own
      (GeneratorMeta.key "IN_DO_FUNC") = none := by kernel_rfl

theorem stored_local :
    (projected true (.called 4 (some ⟨2,true⟩))).scope.legacy = .installed := by kernel_rfl

theorem early_return :
    complete true (.called 1 (some ⟨4,true⟩)) = true := by kernel_rfl

theorem return_inside :
    complete false (.called 4 (some ⟨1,true⟩)) = true := by kernel_rfl

end JsProof.Test262.JumpBlock.Tests

#print axioms JsProof.Test262.JumpBlock.Home
#print axioms JsProof.Test262.JumpBlock.Alias
#print axioms JsProof.Test262.JumpBlock.innerId
#print axioms JsProof.Test262.JumpBlock.outerId
#print axioms JsProof.Test262.JumpBlock.innerFn
#print axioms JsProof.Test262.JumpBlock.outerFn
#print axioms JsProof.Test262.JumpBlock.function_metadata
#print axioms JsProof.Test262.JumpBlock.Scope
#print axioms JsProof.Test262.JumpBlock.extra
#print axioms JsProof.Test262.JumpBlock.instantiate
#print axioms JsProof.Test262.JumpBlock.Scope.enter
#print axioms JsProof.Test262.JumpBlock.Scope.leave
#print axioms JsProof.Test262.JumpBlock.Scope.evaluate
#print axioms JsProof.Test262.JumpBlock.Alias.value
#print axioms JsProof.Test262.JumpBlock.Scope.global
#print axioms JsProof.Test262.JumpBlock.global_alias
#print axioms JsProof.Test262.JumpBlock.global_function
#print axioms JsProof.Test262.JumpBlock.skip
#print axioms JsProof.Test262.JumpBlock.publish
#print axioms JsProof.Test262.JumpBlock.strict_excludes
#print axioms JsProof.Test262.JumpBlock.Name
#print axioms JsProof.Test262.JumpBlock.Numbers
#print axioms JsProof.Test262.JumpBlock.Numbers.read
#print axioms JsProof.Test262.JumpBlock.Numbers.put
#print axioms JsProof.Test262.JumpBlock.Event
#print axioms JsProof.Test262.JumpBlock.Store
#print axioms JsProof.Test262.JumpBlock.Act
#print axioms JsProof.Test262.JumpBlock.Out
#print axioms JsProof.Test262.JumpBlock.Store.inspect
#print axioms JsProof.Test262.JumpBlock.Store.set
#print axioms JsProof.Test262.JumpBlock.initial
#print axioms JsProof.Test262.JumpBlock.increase
#print axioms JsProof.Test262.JumpBlock.set
#print axioms JsProof.Test262.JumpBlock.maybeReturn
#print axioms JsProof.Test262.JumpBlock.jump
#print axioms JsProof.Test262.JumpBlock.follow
#print axioms JsProof.Test262.JumpBlock.forwarding
#print axioms JsProof.Test262.JumpBlock.declaration
#print axioms JsProof.Test262.JumpBlock.around
#print axioms JsProof.Test262.JumpBlock.around_iff
#print axioms JsProof.Test262.JumpBlock.dead_declaration
#print axioms JsProof.Test262.JumpBlock.label
#print axioms JsProof.Test262.JumpBlock.cycle
#print axioms JsProof.Test262.JumpBlock.doZero
#print axioms JsProof.Test262.JumpBlock.do_iff
#print axioms JsProof.Test262.JumpBlock.one_pass
#print axioms JsProof.Test262.JumpBlock.leave
#print axioms JsProof.Test262.JumpBlock.cross
#print axioms JsProof.Test262.JumpBlock.bare
#print axioms JsProof.Test262.JumpBlock.Nested
#print axioms JsProof.Test262.JumpBlock.Form
#print axioms JsProof.Test262.JumpBlock.Form.home
#print axioms JsProof.Test262.JumpBlock.Form.nested
#print axioms JsProof.Test262.JumpBlock.outerName
#print axioms JsProof.Test262.JumpBlock.innerName
#print axioms JsProof.Test262.JumpBlock.inner
#print axioms JsProof.Test262.JumpBlock.prelude
#print axioms JsProof.Test262.JumpBlock.primary
#print axioms JsProof.Test262.JumpBlock.another
#print axioms JsProof.Test262.JumpBlock.main
#print axioms JsProof.Test262.JumpBlock.call
#print axioms JsProof.Test262.JumpBlock.scriptBody
#print axioms JsProof.Test262.JumpBlock.execute
#print axioms JsProof.Test262.JumpBlock.call_iff
#print axioms JsProof.Test262.JumpBlock.another_ends
#print axioms JsProof.Test262.JumpBlock.leaves_both
#print axioms JsProof.Test262.JumpBlock.after_break
#print axioms JsProof.Test262.JumpBlock.projected
#print axioms JsProof.Test262.JumpBlock.Finished
#print axioms JsProof.Test262.JumpBlock.complete
#print axioms JsProof.Test262.JumpBlock.complete_iff
#print axioms JsProof.Test262.JumpBlock.abrupt_global
#print axioms JsProof.Test262.JumpBlock.scoped_result
#print axioms JsProof.Test262.JumpBlock.Trial
#print axioms JsProof.Test262.JumpBlock.test
#print axioms JsProof.Test262.JumpBlock.failure_iff
#print axioms JsProof.Test262.JumpBlock.short
#print axioms JsProof.Test262.JumpBlock.eager
#print axioms JsProof.Test262.JumpBlock.conclude
#print axioms JsProof.Test262.JumpBlock.Numbers.fits
#print axioms JsProof.Test262.JumpBlock.small
#print axioms JsProof.Test262.JumpBlock.matched
#print axioms JsProof.Test262.JumpBlock.final_value
#print axioms JsProof.Test262.JumpBlock.Program
#print axioms JsProof.Test262.JumpBlock.Scenario
#print axioms JsProof.Test262.JumpBlock.verify
#print axioms JsProof.Test262.JumpBlock.verify_iff
#print axioms JsProof.Test262.JumpBlock.Observed
#print axioms JsProof.Test262.JumpBlock.check
#print axioms JsProof.Test262.JumpBlock.check_iff
#print axioms JsProof.Test262.JumpBlock.from_result
#print axioms JsProof.Test262.JumpBlock.global_skip
#print axioms JsProof.Test262.JumpBlock.lex
#print axioms JsProof.Test262.JumpBlock.number
#print axioms JsProof.Test262.JumpBlock.readIncrement
#print axioms JsProof.Test262.JumpBlock.early
#print axioms JsProof.Test262.JumpBlock.breakTo
#print axioms JsProof.Test262.JumpBlock.doHead
#print axioms JsProof.Test262.JumpBlock.doEnd
#print axioms JsProof.Test262.JumpBlock.subloop
#print axioms JsProof.Test262.JumpBlock.called
#print axioms JsProof.Test262.JumpBlock.globalBody
#print axioms JsProof.Test262.JumpBlock.functionDecl
#print axioms JsProof.Test262.JumpBlock.readBody
#print axioms JsProof.Test262.JumpBlock.mismatch
#print axioms JsProof.Test262.JumpBlock.operands
#print axioms JsProof.Test262.JumpBlock.fragment
#print axioms JsProof.Test262.JumpBlock.message
#print axioms JsProof.Test262.JumpBlock.parse
#print axioms JsProof.Test262.JumpBlock.Pass
#print axioms JsProof.Test262.JumpBlock.pass_both
#print axioms JsProof.Test262.JumpBlock.replay
#print axioms JsProof.Test262.JumpBlock.Tests.global_exit
#print axioms JsProof.Test262.JumpBlock.Tests.bound
#print axioms JsProof.Test262.JumpBlock.Tests.through
#print axioms JsProof.Test262.JumpBlock.Tests.wrong_count
#print axioms JsProof.Test262.JumpBlock.Tests.blind
#print axioms JsProof.Test262.JumpBlock.Tests.weak_guard
#print axioms JsProof.Test262.JumpBlock.Tests.last_both
#print axioms JsProof.Test262.JumpBlock.Tests.missing
#print axioms JsProof.Test262.JumpBlock.Tests.line_break
#print axioms JsProof.Test262.JumpBlock.Tests.outside
#print axioms JsProof.Test262.JumpBlock.Tests.legacy_global
#print axioms JsProof.Test262.JumpBlock.Tests.lexical_global
#print axioms JsProof.Test262.JumpBlock.Tests.lexical_local
#print axioms JsProof.Test262.JumpBlock.Tests.stored_local
#print axioms JsProof.Test262.JumpBlock.Tests.early_return
#print axioms JsProof.Test262.JumpBlock.Tests.return_inside
