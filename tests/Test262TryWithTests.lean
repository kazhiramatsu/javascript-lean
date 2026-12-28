import Test262TryWith
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryWith.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def init := "var myObj={p1:'r',p2:'s',p3:'t',value:'v',valueOf:function(){return 'v';},parseInt:function(){return 'v';},NaN:'n',Infinity:'f',eval:function(){return 'v';},parseFloat:function(){return 'v';},isNaN:function(){return 'v';},isFinite:function(){return 'v';}};"

def guardEq (x v : String) := "if(myObj." ++ x ++ "!=='" ++ v ++ "')throw new Test262Error('bad');"
def expect (v : String) := "if(e!=='" ++ v ++ "')throw new Test262Error('bad'+e);"

def sample (second third last : String) :=
  init ++ "try{with(myObj){throw 'z';}}catch(e){" ++ expect "z" ++ "}" ++
  "with(myObj){try{throw p1;}catch(e){" ++ expect second ++ "p1='a';}}" ++ guardEq "p1" "a" ++
  "with(myObj){try{p1='b';throw p2;}catch(e){" ++ expect "s" ++
  "p1='c';}finally{p2='d';}}" ++ guardEq "p1" "c" ++ guardEq "p2" third ++
  "myObj.p1='e';try{with(myObj){try{throw p3;}finally{p1='f';}}}catch(e){}" ++ guardEq "p1" last

theorem hit : accepted (sample "r" "d" "f") = true := by kernel_rfl
theorem wrong : accepted (sample "r" "s" "f") = false := by kernel_rfl
theorem mismatch : accepted (sample "s" "d" "f") = false := by kernel_rfl
theorem unclean : accepted (sample "r" "d" "e") = false := by kernel_rfl
theorem suffix : accepted (sample "r" "d" "f" ++ "myObj.p2='x';") = false := by kernel_rfl
theorem strict : ¬Pass true src := no_strict src


end JsProof.Test262.TryWith.Tests

#print axioms JsProof.Test262.TryWith.V
#print axioms JsProof.Test262.TryWith.Action
#print axioms JsProof.Test262.TryWith.Handler
#print axioms JsProof.Test262.TryWith.Literal
#print axioms JsProof.Test262.TryWith.Literal.object
#print axioms JsProof.Test262.TryWith.Literal.initial
#print axioms JsProof.Test262.TryWith.ctx
#print axioms JsProof.Test262.TryWith.objectRecord
#print axioms JsProof.Test262.TryWith.claim
#print axioms JsProof.Test262.TryWith.Claimed
#print axioms JsProof.Test262.TryWith.claimed_iff
#print axioms JsProof.Test262.TryWith.retrieve
#print axioms JsProof.Test262.TryWith.store
#print axioms JsProof.Test262.TryWith.store_iff
#print axioms JsProof.Test262.TryWith.retrieve_owner
#print axioms JsProof.Test262.TryWith.intercept
#print axioms JsProof.Test262.TryWith.unscopable
#print axioms JsProof.Test262.TryWith.Payload
#print axioms JsProof.Test262.TryWith.Payload.get
#print axioms JsProof.Test262.TryWith.change
#print axioms JsProof.Test262.TryWith.Trial
#print axioms JsProof.Test262.TryWith.Trial.body
#print axioms JsProof.Test262.TryWith.Trial.handler
#print axioms JsProof.Test262.TryWith.put
#print axioms JsProof.Test262.TryWith.Trial.finish
#print axioms JsProof.Test262.TryWith.Trial.run
#print axioms JsProof.Test262.TryWith.Trial.Flow
#print axioms JsProof.Test262.TryWith.Trial.Changes
#print axioms JsProof.Test262.TryWith.run_iff
#print axioms JsProof.Test262.TryWith.body_iff
#print axioms JsProof.Test262.TryWith.cleaned
#print axioms JsProof.Test262.TryWith.changes_iff
#print axioms JsProof.Test262.TryWith.setMember
#print axioms JsProof.Test262.TryWith.member_iff
#print axioms JsProof.Test262.TryWith.throwP3
#print axioms JsProof.Test262.TryWith.inner
#print axioms JsProof.Test262.TryWith.propagated
#print axioms JsProof.Test262.TryWith.outer
#print axioms JsProof.Test262.TryWith.Relayed
#print axioms JsProof.Test262.TryWith.carries
#print axioms JsProof.Test262.TryWith.outer_iff
#print axioms JsProof.Test262.TryWith.verifies
#print axioms JsProof.Test262.TryWith.Verified
#print axioms JsProof.Test262.TryWith.verifies_iff
#print axioms JsProof.Test262.TryWith.Program
#print axioms JsProof.Test262.TryWith.run
#print axioms JsProof.Test262.TryWith.Executed
#print axioms JsProof.Test262.TryWith.changed
#print axioms JsProof.Test262.TryWith.ask
#print axioms JsProof.Test262.TryWith.executed_iff
#print axioms JsProof.Test262.TryWith.check
#print axioms JsProof.Test262.TryWith.Observed
#print axioms JsProof.Test262.TryWith.check_iff
#print axioms JsProof.Test262.TryWith.lex
#print axioms JsProof.Test262.TryWith.literal
#print axioms JsProof.Test262.TryWith.scope
#print axioms JsProof.Test262.TryWith.begin
#print axioms JsProof.Test262.TryWith.caught
#print axioms JsProof.Test262.TryWith.cleanup
#print axioms JsProof.Test262.TryWith.assignment
#print axioms JsProof.Test262.TryWith.guardValue
#print axioms JsProof.Test262.TryWith.exception
#print axioms JsProof.Test262.TryWith.observation
#print axioms JsProof.Test262.TryWith.transfer
#print axioms JsProof.Test262.TryWith.introTrial
#print axioms JsProof.Test262.TryWith.secondTrial
#print axioms JsProof.Test262.TryWith.thirdTrial
#print axioms JsProof.Test262.TryWith.parse
#print axioms JsProof.Test262.TryWith.Pass
#print axioms JsProof.Test262.TryWith.pass_sloppy
#print axioms JsProof.Test262.TryWith.replay
#print axioms JsProof.Test262.TryWith.no_strict
#print axioms JsProof.Test262.TryWith.Tests.hit
#print axioms JsProof.Test262.TryWith.Tests.wrong
#print axioms JsProof.Test262.TryWith.Tests.mismatch
#print axioms JsProof.Test262.TryWith.Tests.unclean
#print axioms JsProof.Test262.TryWith.Tests.suffix
#print axioms JsProof.Test262.TryWith.Tests.strict
