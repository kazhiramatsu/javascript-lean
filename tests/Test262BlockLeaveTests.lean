import Test262BlockLeave
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.BlockLeave.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


def nested (n next : String) :=
  "(function(x){ label:for(var i=0;i<" ++ n ++ ";++i){let x='a'+i;"
  ++ "for(var j=0;j<4;++j){let x='b'+j;continue " ++ next ++ ";}}"
  ++ "assert.sameValue(x,'root');})('root');"

theorem tenJumps : accepts (nested "10" "label") = true := by kernel_rfl

theorem calledAfterThrow :
    accepts ("function f(){} (function(x){try{let x=4;throw 9;}"
      ++ "catch(e){}finally{f();assert.sameValue(x,6);}})(6);") = true := by kernel_rfl

theorem wrongLabel : accepts (nested "3" "other") = false := by kernel_rfl

theorem brokenContinue :
    accepts (nested "3" "\nlabel") = false := by kernel_rfl

theorem noTurn :
    accepts (nested "0" "label") = false := by kernel_rfl

theorem namedBreak :
    accepts ("(function(x){label:{let x='B';{let x='C';break label;}}"
      ++ "assert.sameValue(x,'A');})('A');") = true := by kernel_rfl

theorem innerCannotLeak :
    accepts ("(function(x){label:{let x='B';{let x='C';break label;}}"
      ++ "assert.sameValue(x,'C');})('A');") = false := by kernel_rfl

theorem falseGuard :
    accepts ("do{let x=1;assert.sameValue(x,1);{let x=2;assert.sameValue(x,2);"
      ++ "continue;assert(false);}}while(false);") = true := by kernel_rfl

theorem repeatNotSupported :
    accepts ("do{let x=1;assert.sameValue(x,1);{let x=2;assert.sameValue(x,2);"
      ++ "continue;assert(false);}}while(true);") = false := by kernel_rfl

theorem skippedFailure :
    accepts ("{let x=1;L:{let x=2;assert.sameValue(x,2);break L;assert(false);}"
      ++ "assert.sameValue(x,1);}") = true := by kernel_rfl

theorem swallowedProbe :
    accepts ("try{(function(x){try{let x=8;throw 7;}"
      ++ "finally{assert.sameValue(x,8);}})(1);}catch(e){}") = false := by kernel_rfl

theorem preservedThrow :
    accepts ("try{(function(x){try{let x=8;throw 7;}"
      ++ "finally{assert.sameValue(x,1);}})(1);}catch(e){}") = true := by kernel_rfl

theorem truncatedCall :
    accepts ("function f(){}(function(x){try{let x=8;throw 7;}"
      ++ "catch(e){assert.sameValue(x,1);}})(1);") = false := by kernel_rfl


end JsProof.Test262.BlockLeave.Tests

#print axioms JsProof.Test262.BlockLeave.Frame
#print axioms JsProof.Test262.BlockLeave.Iteration
#print axioms JsProof.Test262.BlockLeave.Iteration.value
#print axioms JsProof.Test262.BlockLeave.Counted
#print axioms JsProof.Test262.BlockLeave.localX
#print axioms JsProof.Test262.BlockLeave.Counted.label
#print axioms JsProof.Test262.BlockLeave.Counted.body
#print axioms JsProof.Test262.BlockLeave.test
#print axioms JsProof.Test262.BlockLeave.hits
#print axioms JsProof.Test262.BlockLeave.increment
#print axioms JsProof.Test262.BlockLeave.repeatLoop
#print axioms JsProof.Test262.BlockLeave.Turns
#print axioms JsProof.Test262.BlockLeave.repeat_iff
#print axioms JsProof.Test262.BlockLeave.joined
#print axioms JsProof.Test262.BlockLeave.inner_escapes
#print axioms JsProof.Test262.BlockLeave.Turns.frame
#print axioms JsProof.Test262.BlockLeave.increment_write
#print axioms JsProof.Test262.BlockLeave.Middle
#print axioms JsProof.Test262.BlockLeave.execute
#print axioms JsProof.Test262.BlockLeave.Cross
#print axioms JsProof.Test262.BlockLeave.cross_iff
#print axioms JsProof.Test262.BlockLeave.Cross.frame
#print axioms JsProof.Test262.BlockLeave.jump_skips
#print axioms JsProof.Test262.BlockLeave.Program
#print axioms JsProof.Test262.BlockLeave.setup
#print axioms JsProof.Test262.BlockLeave.evaluate
#print axioms JsProof.Test262.BlockLeave.Path
#print axioms JsProof.Test262.BlockLeave.Effects
#print axioms JsProof.Test262.BlockLeave.evaluate_iff
#print axioms JsProof.Test262.BlockLeave.Path.restoration
#print axioms JsProof.Test262.BlockLeave.Path.with_call
#print axioms JsProof.Test262.BlockLeave.accepted
#print axioms JsProof.Test262.BlockLeave.accepted_iff
#print axioms JsProof.Test262.BlockLeave.check
#print axioms JsProof.Test262.BlockLeave.check_iff
#print axioms JsProof.Test262.BlockLeave.lex
#print axioms JsProof.Test262.BlockLeave.Read.before
#print axioms JsProof.Test262.BlockLeave.Read.observe
#print axioms JsProof.Test262.BlockLeave.Read.checkX
#print axioms JsProof.Test262.BlockLeave.Read.probe
#print axioms JsProof.Test262.BlockLeave.Read.initX
#print axioms JsProof.Test262.BlockLeave.Read.declaration
#print axioms JsProof.Test262.BlockLeave.Read.jump
#print axioms JsProof.Test262.BlockLeave.Read.terminal
#print axioms JsProof.Test262.BlockLeave.Read.layers
#print axioms JsProof.Test262.BlockLeave.Read.catchStart
#print axioms JsProof.Test262.BlockLeave.Read.finallyProbe
#print axioms JsProof.Test262.BlockLeave.Read.tryBody
#print axioms JsProof.Test262.BlockLeave.Read.invocation
#print axioms JsProof.Test262.BlockLeave.Read.through
#print axioms JsProof.Test262.BlockLeave.Read.labeled
#print axioms JsProof.Test262.BlockLeave.Read.iteration
#print axioms JsProof.Test262.BlockLeave.Read.forBody
#print axioms JsProof.Test262.BlockLeave.Read.counted
#print axioms JsProof.Test262.BlockLeave.Read.paired
#print axioms JsProof.Test262.BlockLeave.Read.wrapper
#print axioms JsProof.Test262.BlockLeave.Read.script
#print axioms JsProof.Test262.BlockLeave.parse
#print axioms JsProof.Test262.BlockLeave.parse_iff
#print axioms JsProof.Test262.BlockLeave.Pass
#print axioms JsProof.Test262.BlockLeave.pass_both
#print axioms JsProof.Test262.BlockLeave.replay
#print axioms JsProof.Test262.BlockLeave.Pass.effects
#print axioms JsProof.Test262.BlockLeave.Tests.tenJumps
#print axioms JsProof.Test262.BlockLeave.Tests.calledAfterThrow
#print axioms JsProof.Test262.BlockLeave.Tests.wrongLabel
#print axioms JsProof.Test262.BlockLeave.Tests.brokenContinue
#print axioms JsProof.Test262.BlockLeave.Tests.noTurn
#print axioms JsProof.Test262.BlockLeave.Tests.namedBreak
#print axioms JsProof.Test262.BlockLeave.Tests.innerCannotLeak
#print axioms JsProof.Test262.BlockLeave.Tests.falseGuard
#print axioms JsProof.Test262.BlockLeave.Tests.repeatNotSupported
#print axioms JsProof.Test262.BlockLeave.Tests.skippedFailure
#print axioms JsProof.Test262.BlockLeave.Tests.swallowedProbe
#print axioms JsProof.Test262.BlockLeave.Tests.preservedThrow
#print axioms JsProof.Test262.BlockLeave.Tests.truncatedCall
