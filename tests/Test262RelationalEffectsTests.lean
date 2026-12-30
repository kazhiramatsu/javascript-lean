import Test262RelationalEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.RelationalEffects.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example (m : Method) (x : Number) :
    Compares (.marked m .string (.number .nan) (.number x)) .le false :=
  (nan_unordered m .string x).2

example : (Trial.marked .string .string .undef .null).final.extra =
    [.inherited 2,.own 2 .string,.inherited 3,.own 3 .string] := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={valueOf:function(){return 6}};assert.sameValue(obj1>obj2,false,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 7}};var obj2={valueOf:function(){return 7}};assert.sameValue(obj1<=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 6}};assert.sameValue(obj1>obj2,false,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 7}};var obj2={toString:function(){return 7}};assert.sameValue(obj1<=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 5}};var obj2={valueOf:function(){return 6}};assert.sameValue(obj1>obj2,false,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 7}};var obj2={valueOf:function(){return 7}};assert.sameValue(obj1<=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 5}};var obj2={toString:function(){return 6}};assert.sameValue(obj1>obj2,false,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 7}};var obj2={toString:function(){return 7}};assert.sameValue(obj1<=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some true := by kernel_rfl
example : inspect "var object={valueOf:function(){return -5;},toString:function(){return \"-5\";}};if(\"-3\"<object){throw new Test262Error(\"unexpected\");}var object={valueOf:function(){return \"-5\";},toString:function(){return -5;}};if(object<\"-3\"){throw new Test262Error(\"unexpected\");}" = some true := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"-5\";},toString:function(){return -5;}};if(\"-3\"<object){throw new Test262Error(\"unexpected\");}var object={valueOf:function(){return \"-5\";},toString:function(){return -5;}};if(object<\"-3\"){throw new Test262Error(\"unexpected\");}" = some false := by kernel_rfl
example : inspect "var object={valueOf:function(){return -5;},toString:function(){return \"-5\";}};if(\"-3\"<object){throw new Test262Error(\"unexpected\");}var object={valueOf:function(){return -5;},toString:function(){return \"-5\";}};if(object<\"-3\"){throw new Test262Error(\"unexpected\");}" = some false := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 8}};var obj2={valueOf:function(){return 7}};assert.sameValue(obj1<=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = some false := by kernel_rfl
example : inspect "var accessed=false;var obj1={toString:function(){accessed=true;return 8}};var obj2={toString:function(){return 7}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,false,\"check\");" = some false := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=false;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return /*\n*/5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");assert(true);" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>=obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj2>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf2:function(){accessed=true;return 5}};var obj2={toString:function(){return 4}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var accessed=false;var obj1={valueOf:function(){accessed=true;return 5}};var obj2={toString:function(){return 9007199254740993}};assert.sameValue(obj1>obj2,true,\"result\");assert.sameValue(accessed,true,\"check\");" = none := by kernel_rfl
example : inspect "var object={valueOf:function(){return -5;},toString:function(){return \"-5\";}};if(\"-3\"<object){throw\nnew Test262Error(\"unexpected\");}var object={valueOf:function(){return \"-5\";},toString:function(){return -5;}};if(object<\"-3\"){throw new Test262Error(\"unexpected\");}" = none := by kernel_rfl
example : inspect "var object={valueOf:function(){return\n-5;},toString:function(){return \"-5\";}};if(\"-3\"<object){throw new Test262Error(\"unexpected\");}var object={valueOf:function(){return \"-5\";},toString:function(){return -5;}};if(object<\"-3\"){throw new Test262Error(\"unexpected\");}" = none := by kernel_rfl

end JsProof.Test262.RelationalEffects.Tests

#print axioms JsProof.Test262.RelationalEffects.Method
#print axioms JsProof.Test262.RelationalEffects.Method.name
#print axioms JsProof.Test262.RelationalEffects.Method.slot
#print axioms JsProof.Test262.RelationalEffects.Visit
#print axioms JsProof.Test262.RelationalEffects.Journal
#print axioms JsProof.Test262.RelationalEffects.Store
#print axioms JsProof.Test262.RelationalEffects.Returned
#print axioms JsProof.Test262.RelationalEffects.Method.events
#print axioms JsProof.Test262.RelationalEffects.Trial
#print axioms JsProof.Test262.RelationalEffects.Trial.left
#print axioms JsProof.Test262.RelationalEffects.Trial.right
#print axioms JsProof.Test262.RelationalEffects.Trial.first
#print axioms JsProof.Test262.RelationalEffects.Trial.second
#print axioms JsProof.Test262.RelationalEffects.Trial.a
#print axioms JsProof.Test262.RelationalEffects.Trial.b
#print axioms JsProof.Test262.RelationalEffects.Trial.front
#print axioms JsProof.Test262.RelationalEffects.Trial.events
#print axioms JsProof.Test262.RelationalEffects.Trial.writes
#print axioms JsProof.Test262.RelationalEffects.Trial.global
#print axioms JsProof.Test262.RelationalEffects.one
#print axioms JsProof.Test262.RelationalEffects.both
#print axioms JsProof.Test262.RelationalEffects.Trial.heap
#print axioms JsProof.Test262.RelationalEffects.Trial.initial
#print axioms JsProof.Test262.RelationalEffects.Trial.between
#print axioms JsProof.Test262.RelationalEffects.Trial.final
#print axioms JsProof.Test262.RelationalEffects.deny
#print axioms JsProof.Test262.RelationalEffects.getGlobal
#print axioms JsProof.Test262.RelationalEffects.Trial.readLeft
#print axioms JsProof.Test262.RelationalEffects.Trial.readRight
#print axioms JsProof.Test262.RelationalEffects.reads
#print axioms JsProof.Test262.RelationalEffects.global_write
#print axioms JsProof.Test262.RelationalEffects.record
#print axioms JsProof.Test262.RelationalEffects.mark
#print axioms JsProof.Test262.RelationalEffects.dispatch
#print axioms JsProof.Test262.RelationalEffects.ops
#print axioms JsProof.Test262.RelationalEffects.symbol
#print axioms JsProof.Test262.RelationalEffects.no_args
#print axioms JsProof.Test262.RelationalEffects.inherited
#print axioms JsProof.Test262.RelationalEffects.inherited_lookup
#print axioms JsProof.Test262.RelationalEffects.conversions
#print axioms JsProof.Test262.RelationalEffects.marked_order
#print axioms JsProof.Test262.RelationalEffects.prefer_value
#print axioms JsProof.Test262.RelationalEffects.Answer
#print axioms JsProof.Test262.RelationalEffects.evaluate
#print axioms JsProof.Test262.RelationalEffects.evaluated
#print axioms JsProof.Test262.RelationalEffects.reduce
#print axioms JsProof.Test262.RelationalEffects.Compares
#print axioms JsProof.Test262.RelationalEffects.evaluate_iff
#print axioms JsProof.Test262.RelationalEffects.Compares.unique
#print axioms JsProof.Test262.RelationalEffects.numeric
#print axioms JsProof.Test262.RelationalEffects.nan_unordered
#print axioms JsProof.Test262.RelationalEffects.Row
#print axioms JsProof.Test262.RelationalEffects.Row.trial
#print axioms JsProof.Test262.RelationalEffects.Program
#print axioms JsProof.Test262.RelationalEffects.check
#print axioms JsProof.Test262.RelationalEffects.success
#print axioms JsProof.Test262.RelationalEffects.marked
#print axioms JsProof.Test262.RelationalEffects.approved
#print axioms JsProof.Test262.RelationalEffects.Runs
#print axioms JsProof.Test262.RelationalEffects.approved_iff
#print axioms JsProof.Test262.RelationalEffects.greater_iff
#print axioms JsProof.Test262.RelationalEffects.less_equal_iff
#print axioms JsProof.Test262.RelationalEffects.Lex.read
#print axioms JsProof.Test262.RelationalEffects.Lex.scan
#print axioms JsProof.Test262.RelationalEffects.Lex.Scanned
#print axioms JsProof.Test262.RelationalEffects.lex
#print axioms JsProof.Test262.RelationalEffects.scanned
#print axioms JsProof.Test262.RelationalEffects.Read.method
#print axioms JsProof.Test262.RelationalEffects.Read.op
#print axioms JsProof.Test262.RelationalEffects.Read.number
#print axioms JsProof.Test262.RelationalEffects.Read.literal
#print axioms JsProof.Test262.RelationalEffects.Read.body
#print axioms JsProof.Test262.RelationalEffects.Read.object
#print axioms JsProof.Test262.RelationalEffects.Read.same
#print axioms JsProof.Test262.RelationalEffects.Read.expected
#print axioms JsProof.Test262.RelationalEffects.Read.observed
#print axioms JsProof.Test262.RelationalEffects.Read.callback
#print axioms JsProof.Test262.RelationalEffects.Read.mixed
#print axioms JsProof.Test262.RelationalEffects.Read.both
#print axioms JsProof.Test262.RelationalEffects.parse
#print axioms JsProof.Test262.RelationalEffects.Pass
#print axioms JsProof.Test262.RelationalEffects.verified
#print axioms JsProof.Test262.RelationalEffects.Pass.replay
