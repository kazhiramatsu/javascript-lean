import Test262TryReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TryReceiver.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def call (first later invoke want : String) :=
  "var global=this;var result;(function(){try{throw function(){this._12_tmp='" ++ first ++
  "';};}catch(e){var obj={};obj.test=function(){this._12_tmp='" ++ later ++ "';};e=obj.test;" ++
  invoke ++ "();result=global._12_tmp;}})();assert.sameValue(result,'" ++ want ++ "','probe');"

theorem rebound : accepted (call "a" "b" "e" "b") = true := by kernel_rfl
theorem stale : accepted (call "a" "b" "e" "a") = false := by kernel_rfl
theorem wrongCall : accepted (call "a" "b" "obj.test" "b") = false := by kernel_rfl
theorem suffix : accepted (call "a" "b" "e" "b" ++ "result='a';") = false := by kernel_rfl
theorem strict : ¬Pass true src := no_strict src

def shadow (value : String) :=
  "var res1=false;var res2=false;var res3=false;(function(){var x_name='h';function foo(){" ++
  "this.x_name='g';}try{throw foo;}catch(e){res1=(x_name==='h');e();res2=(x_name==='" ++
  value ++ "');}res3=(x_name==='h');})();assert(res1,'a');assert(res2,'b');assert(res3,'c');"

theorem local_kept : accepted (shadow "h") = true := by kernel_rfl
theorem global_not_local : accepted (shadow "g") = false := by kernel_rfl


end JsProof.Test262.TryReceiver.Tests

#print axioms JsProof.Test262.TryReceiver.noBox
#print axioms JsProof.Test262.TryReceiver.put
#print axioms JsProof.Test262.TryReceiver.put_iff
#print axioms JsProof.Test262.TryReceiver.Write
#print axioms JsProof.Test262.TryReceiver.Write.valueOf
#print axioms JsProof.Test262.TryReceiver.Write.dispatch
#print axioms JsProof.Test262.TryReceiver.Write.Executed
#print axioms JsProof.Test262.TryReceiver.dispatch_iff
#print axioms JsProof.Test262.TryReceiver.direct
#print axioms JsProof.Test262.TryReceiver.method
#print axioms JsProof.Test262.TryReceiver.strict_no_receiver
#print axioms JsProof.Test262.TryReceiver.Source
#print axioms JsProof.Test262.TryReceiver.Program
#print axioms JsProof.Test262.TryReceiver.text
#print axioms JsProof.Test262.TryReceiver.flag
#print axioms JsProof.Test262.TryReceiver.Program.initial
#print axioms JsProof.Test262.TryReceiver.Program.target
#print axioms JsProof.Test262.TryReceiver.install
#print axioms JsProof.Test262.TryReceiver.Program.attempt
#print axioms JsProof.Test262.TryReceiver.Program.rebind
#print axioms JsProof.Test262.TryReceiver.Program.invoke
#print axioms JsProof.Test262.TryReceiver.invoked_iff
#print axioms JsProof.Test262.TryReceiver.probe
#print axioms JsProof.Test262.TryReceiver.Program.before
#print axioms JsProof.Test262.TryReceiver.Program.after
#print axioms JsProof.Test262.TryReceiver.Program.finish
#print axioms JsProof.Test262.TryReceiver.Program.handler
#print axioms JsProof.Test262.TryReceiver.Program.run
#print axioms JsProof.Test262.TryReceiver.Executed
#print axioms JsProof.Test262.TryReceiver.run_iff
#print axioms JsProof.Test262.TryReceiver.attempt_throws
#print axioms JsProof.Test262.TryReceiver.Executed.target
#print axioms JsProof.Test262.TryReceiver.from_method
#print axioms JsProof.Test262.TryReceiver.reassigned
#print axioms JsProof.Test262.TryReceiver.rebound_body
#print axioms JsProof.Test262.TryReceiver.expectedWrite
#print axioms JsProof.Test262.TryReceiver.confirm
#print axioms JsProof.Test262.TryReceiver.Confirmed
#print axioms JsProof.Test262.TryReceiver.confirm_iff
#print axioms JsProof.Test262.TryReceiver.check
#print axioms JsProof.Test262.TryReceiver.Observed
#print axioms JsProof.Test262.TryReceiver.check_iff
#print axioms JsProof.Test262.TryReceiver.separated
#print axioms JsProof.Test262.TryReceiver.lex
#print axioms JsProof.Test262.TryReceiver.Reader
#print axioms JsProof.Test262.TryReceiver.permitted
#print axioms JsProof.Test262.TryReceiver.name
#print axioms JsProof.Test262.TryReceiver.member
#print axioms JsProof.Test262.TryReceiver.functionValue
#print axioms JsProof.Test262.TryReceiver.testMethod
#print axioms JsProof.Test262.TryReceiver.catchBlock
#print axioms JsProof.Test262.TryReceiver.begin
#print axioms JsProof.Test262.TryReceiver.invoke
#print axioms JsProof.Test262.TryReceiver.openIife
#print axioms JsProof.Test262.TryReceiver.closeIife
#print axioms JsProof.Test262.TryReceiver.localProbe
#print axioms JsProof.Test262.TryReceiver.startResult
#print axioms JsProof.Test262.TryReceiver.assertFlag
#print axioms JsProof.Test262.TryReceiver.localScript
#print axioms JsProof.Test262.TryReceiver.operand
#print axioms JsProof.Test262.TryReceiver.globalScript
#print axioms JsProof.Test262.TryReceiver.parse
#print axioms JsProof.Test262.TryReceiver.Pass
#print axioms JsProof.Test262.TryReceiver.pass_sloppy
#print axioms JsProof.Test262.TryReceiver.replay
#print axioms JsProof.Test262.TryReceiver.no_strict
#print axioms JsProof.Test262.TryReceiver.Tests.rebound
#print axioms JsProof.Test262.TryReceiver.Tests.stale
#print axioms JsProof.Test262.TryReceiver.Tests.wrongCall
#print axioms JsProof.Test262.TryReceiver.Tests.suffix
#print axioms JsProof.Test262.TryReceiver.Tests.strict
#print axioms JsProof.Test262.TryReceiver.Tests.local_kept
#print axioms JsProof.Test262.TryReceiver.Tests.global_not_local
