import Test262JumpCatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpCatch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def source (mode stop want : String) :=
  "var x=0,y=0;(function(){FOR:for(;;){try{x++;if(x===" ++ stop ++
    ")return;throw 17;}catch(e){" ++ mode ++ ";}}})();if(x!==" ++ want ++
    "){throw new Test262Error('post');}"

example : accepted (source "continue FOR" "23" "23") = true := by kernel_rfl
example : accepted (source "break" "23" "23") = false := by kernel_rfl
example : accepted (source "continue" "2" "2") = true := by kernel_rfl
example : accepted (source "break FOR" "2" "1") = true := by kernel_rfl
example : accepted (source "continue FOR" "2" "1") = false := by kernel_rfl
example : accepted (source "continue FOR" "1" "1") = false := by kernel_rfl
example : accepted (source "continue FOR" "0" "0") = false := by kernel_rfl
example : accepted (source "continue\nFOR" "7" "7") = false := by kernel_rfl
example : accepted (source "continue OTHER" "7" "7") = false := by kernel_rfl
example : accepted (source "break FOR; y++" "7" "1") = false := by kernel_rfl
example : accepted (source "continue FOR" "7" "7" ++ "x++;") = false := by kernel_rfl
example : accepted (source "continue FOR" "9007199254740991" "9007199254740991") = true := by kernel_rfl
example : invoke ⟨true,false,3,7,3⟩ 2 {} = none := by kernel_rfl
example : invoke ⟨true,false,3,7,3⟩ 3 {} = some (.ok .undef,⟨3,0,[GeneratorMeta.num 7,GeneratorMeta.num 7]⟩) := by kernel_rfl
example : scriptRun ⟨false,true,3,7,3⟩ 1 =
    some (.thrown (.object 0),⟨1,0,[GeneratorMeta.num 7]⟩) := by kernel_rfl
example : TryLoop.route ["a","b"] (.next (some "b") (some 3)) = .next none (some 3) := by kernel_rfl
example : TryLoop.route ["b"] (.next (some "a") (some 3)) =
    .next (some "a") (some 3) := by kernel_rfl

end JsProof.Test262.JumpCatch.Tests

#print axioms JsProof.Test262.TryLoop.receives
#print axioms JsProof.Test262.TryLoop.receives_iff
#print axioms JsProof.Test262.TryLoop.route
#print axioms JsProof.Test262.TryLoop.adapt
#print axioms JsProof.Test262.TryLoop.routed
#print axioms JsProof.Test262.TryLoop.resume
#print axioms JsProof.Test262.TryLoop.outer
#print axioms JsProof.Test262.TryLoop.leaves
#print axioms JsProof.Test262.JumpCatch.no_negative_zero
#print axioms JsProof.Test262.JumpCatch.equal_iff
#print axioms JsProof.Test262.JumpCatch.State
#print axioms JsProof.Test262.JumpCatch.Program
#print axioms JsProof.Test262.JumpCatch.Program.target
#print axioms JsProof.Test262.JumpCatch.bump
#print axioms JsProof.Test262.JumpCatch.record
#print axioms JsProof.Test262.JumpCatch.protectedBody
#print axioms JsProof.Test262.JumpCatch.transfer
#print axioms JsProof.Test262.JumpCatch.handler
#print axioms JsProof.Test262.JumpCatch.iteration
#print axioms JsProof.Test262.JumpCatch.try_iff
#print axioms JsProof.Test262.JumpCatch.terminal
#print axioms JsProof.Test262.JumpCatch.intercepted
#print axioms JsProof.Test262.JumpCatch.machine
#print axioms JsProof.Test262.JumpCatch.caught
#print axioms JsProof.Test262.JumpCatch.stopped
#print axioms JsProof.Test262.JumpCatch.one_return
#print axioms JsProof.Test262.JumpCatch.one_break
#print axioms JsProof.Test262.JumpCatch.one_continue
#print axioms JsProof.Test262.JumpCatch.close_break
#print axioms JsProof.Test262.JumpCatch.finalState
#print axioms JsProof.Test262.JumpCatch.run_continue
#print axioms JsProof.Test262.JumpCatch.state_eq
#print axioms JsProof.Test262.JumpCatch.attempt
#print axioms JsProof.Test262.JumpCatch.invoke
#print axioms JsProof.Test262.JumpCatch.Call
#print axioms JsProof.Test262.JumpCatch.Call.exact
#print axioms JsProof.Test262.JumpCatch.ticks
#print axioms JsProof.Test262.JumpCatch.faults
#print axioms JsProof.Test262.JumpCatch.Final
#print axioms JsProof.Test262.JumpCatch.reaches
#print axioms JsProof.Test262.JumpCatch.exact_cost
#print axioms JsProof.Test262.JumpCatch.verification
#print axioms JsProof.Test262.JumpCatch.scriptRun
#print axioms JsProof.Test262.JumpCatch.observed_limit
#print axioms JsProof.Test262.JumpCatch.actual
#print axioms JsProof.Test262.JumpCatch.check
#print axioms JsProof.Test262.JumpCatch.Observed
#print axioms JsProof.Test262.JumpCatch.check_iff
#print axioms JsProof.Test262.JumpCatch.counterexample
#print axioms JsProof.Test262.JumpCatch.lex
#print axioms JsProof.Test262.JumpCatch.jump
#print axioms JsProof.Test262.JumpCatch.parse
#print axioms JsProof.Test262.JumpCatch.Pass
#print axioms JsProof.Test262.JumpCatch.pass_both
#print axioms JsProof.Test262.JumpCatch.replay
