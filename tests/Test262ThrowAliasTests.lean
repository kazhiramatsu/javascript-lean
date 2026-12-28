import Test262ThrowAlias
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ThrowAlias.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fixture (access action want : String) :=
  "var myObj={p1:'first',p2:'',p3:'',value:'second'," ++
  "valueOf:function(){return 'v';},parseInt:function(){return 'p';},NaN:'',Infinity:''," ++
  "eval:function(){return 'called';},parseFloat:function(){return 'f';}," ++
  "isNaN:function(){return 'n';},isFinite:function(){return 'i';},i:2,}\n" ++
  "try{throw myObj;}catch(e){" ++
  "if(e.p1!=='first') throw new Test262Error('x'+e.p1);" ++
  "if(e.value!=='second') throw new Test262Error('y'+e.p1);" ++
  "if(" ++ access ++ "!=='called') throw new Test262Error('z'+e.eval());}" ++
  "myObj.i=3\ntry{throw myObj;}catch(e){" ++ action ++ "}" ++
  "if(myObj.i!==" ++ want ++ ") throw new Test262Error('write');"

theorem alias : accepted (fixture "e.eval()" "e.i=4;" "4") = true := by kernel_rfl
theorem stale : accepted (fixture "e.eval()" "e.i=4;" "3") = false := by kernel_rfl

theorem noChange : accepted (fixture "e.eval()" "" "3") = true := by kernel_rfl
theorem directEval : accepted (fixture "eval('called')" "" "3") = false := by kernel_rfl
theorem otherReceiver : accepted (fixture "e.eval()" "myObj.i=4;" "4") = false := by kernel_rfl
theorem shadow : accepted (fixture "e.eval()" "var e={};e.i=4;" "4") = false := by kernel_rfl
theorem trailing : accepted (fixture "e.eval()" "" "3" ++ "myObj.i=2;") = false := by kernel_rfl

end JsProof.Test262.ThrowAlias.Tests

#print axioms JsProof.Test262.TryFlow.catcher
#print axioms JsProof.Test262.TryFlow.catcher_iff
#print axioms JsProof.Test262.TryFlow.empty_ref
#print axioms JsProof.Test262.TryFlow.replace
#print axioms JsProof.Test262.TryFlow.replace_iff
#print axioms JsProof.Test262.TryFlow.replaced
#print axioms JsProof.Test262.TryFlow.data_read
#print axioms JsProof.Test262.TryFlow.alias_read
#print axioms JsProof.Test262.ThrowAlias.Methods
#print axioms JsProof.Test262.ThrowAlias.Literal
#print axioms JsProof.Test262.ThrowAlias.field
#print axioms JsProof.Test262.ThrowAlias.str
#print axioms JsProof.Test262.ThrowAlias.num
#print axioms JsProof.Test262.ThrowAlias.data
#print axioms JsProof.Test262.ThrowAlias.Literal.object
#print axioms JsProof.Test262.ThrowAlias.World
#print axioms JsProof.Test262.ThrowAlias.Literal.world
#print axioms JsProof.Test262.ThrowAlias.method
#print axioms JsProof.Test262.ThrowAlias.invoke
#print axioms JsProof.Test262.ThrowAlias.own_eval
#print axioms JsProof.Test262.ThrowAlias.own_i
#print axioms JsProof.Test262.ThrowAlias.Expectations
#print axioms JsProof.Test262.ThrowAlias.read
#print axioms JsProof.Test262.ThrowAlias.inspect
#print axioms JsProof.Test262.ThrowAlias.Expectations.Hold
#print axioms JsProof.Test262.ThrowAlias.str_injective
#print axioms JsProof.Test262.ThrowAlias.inspect_iff
#print axioms JsProof.Test262.ThrowAlias.Row
#print axioms JsProof.Test262.ThrowAlias.put
#print axioms JsProof.Test262.ThrowAlias.Put
#print axioms JsProof.Test262.ThrowAlias.put_iff
#print axioms JsProof.Test262.ThrowAlias.update
#print axioms JsProof.Test262.ThrowAlias.handling
#print axioms JsProof.Test262.ThrowAlias.Handling
#print axioms JsProof.Test262.ThrowAlias.handling_iff
#print axioms JsProof.Test262.ThrowAlias.handling_effect
#print axioms JsProof.Test262.ThrowAlias.Row.run
#print axioms JsProof.Test262.ThrowAlias.Row.Proved
#print axioms JsProof.Test262.ThrowAlias.row_iff
#print axioms JsProof.Test262.ThrowAlias.Rows
#print axioms JsProof.Test262.ThrowAlias.rows
#print axioms JsProof.Test262.ThrowAlias.rows_iff
#print axioms JsProof.Test262.ThrowAlias.Stores
#print axioms JsProof.Test262.ThrowAlias.initial
#print axioms JsProof.Test262.ThrowAlias.Put.written
#print axioms JsProof.Test262.ThrowAlias.Handling.written
#print axioms JsProof.Test262.ThrowAlias.Row.Proved.last
#print axioms JsProof.Test262.ThrowAlias.RowChecks
#print axioms JsProof.Test262.ThrowAlias.Rows.visible
#print axioms JsProof.Test262.ThrowAlias.Program
#print axioms JsProof.Test262.ThrowAlias.run
#print axioms JsProof.Test262.ThrowAlias.Observed
#print axioms JsProof.Test262.ThrowAlias.check
#print axioms JsProof.Test262.ThrowAlias.check_iff
#print axioms JsProof.Test262.ThrowAlias.lex
#print axioms JsProof.Test262.ThrowAlias.Reader
#print axioms JsProof.Test262.ThrowAlias.small
#print axioms JsProof.Test262.ThrowAlias.constant
#print axioms JsProof.Test262.ThrowAlias.functionField
#print axioms JsProof.Test262.ThrowAlias.literal
#print axioms JsProof.Test262.ThrowAlias.begin
#print axioms JsProof.Test262.ThrowAlias.assertion
#print axioms JsProof.Test262.ThrowAlias.claims
#print axioms JsProof.Test262.ThrowAlias.readRow
#print axioms JsProof.Test262.ThrowAlias.others
#print axioms JsProof.Test262.ThrowAlias.parse
#print axioms JsProof.Test262.ThrowAlias.Pass
#print axioms JsProof.Test262.ThrowAlias.pass_both
#print axioms JsProof.Test262.ThrowAlias.replay
#print axioms JsProof.Test262.ThrowAlias.Tests.alias
#print axioms JsProof.Test262.ThrowAlias.Tests.stale
#print axioms JsProof.Test262.ThrowAlias.Tests.noChange
#print axioms JsProof.Test262.ThrowAlias.Tests.directEval
#print axioms JsProof.Test262.ThrowAlias.Tests.otherReceiver
#print axioms JsProof.Test262.ThrowAlias.Tests.shadow
#print axioms JsProof.Test262.ThrowAlias.Tests.trailing
