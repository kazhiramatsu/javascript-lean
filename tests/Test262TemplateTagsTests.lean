import Test262TemplateTags
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateTags.Tests


open GeneratorMeta (ascii)
def accepts (m : Mode) (s : String) : Bool :=
  match lex s with
  | .ok ts => match read m ts with
    | some p => check p
    | none => false
  | .error _ => false



def pair (expected : String) :=
  "var context=null;var fn=function(){return function(){context=this;};};" ++
  "fn()`x`;assert.sameValue(context," ++ expected ++ ");" ++
  "fn=function(){return ()=>{context=this;};};context=null;" ++
  "fn()`y`;assert.sameValue(context," ++ expected ++ ");"

def member := "var context;var obj={fn:function(){context=this;}};" ++
  "obj.fn``;assert.sameValue(context,obj);"

theorem this_lexical : accepts .strict (pair "undefined") = true := by kernel_rfl
theorem mode_confusion : accepts .sloppy (pair "undefined") = false := by kernel_rfl

def base :=
  "var number=2;var string='';var object={};function fn(){return 'z';}var calls;" ++
  "calls=0;(function(){calls++;assert.sameValue(arguments.length,1);})``;" ++
  "assert.sameValue(calls,1);calls=0;(function(){return function(site,n,s,o,f,r){" ++
  "calls++;assert.sameValue(n,number);assert.sameValue(s,string);" ++
  "assert.sameValue(o,object);assert.sameValue(f,fn);assert.sameValue(r,'z');" ++
  "assert.sameValue(arguments.length,6);};})()`${number}${string}"

def showArgs (holes : String) :=
  base ++ holes ++ "`;assert.sameValue(calls,1);"

theorem bindings : accepts .both (showArgs "${object}${fn}${fn()}") = true := by kernel_rfl

theorem swapped : accepts .both (showArgs "${fn}${object}${fn()}") = false := by kernel_rfl
theorem missingCall : accepts .both (showArgs "${object}${fn}${fn}") = false := by kernel_rfl
theorem ordinary : accepts .sloppy (pair "this") = true := by kernel_rfl
theorem memberRef : accepts .both member = true := by kernel_rfl
theorem trailing : accepts .both (member ++ "ctx;") = false := by kernel_rfl


end JsProof.Test262.TemplateTags.Tests

#print axioms JsProof.Test262.TemplateTags.Mode
#print axioms JsProof.Test262.TemplateTags.Term
#print axioms JsProof.Test262.TemplateTags.Code
#print axioms JsProof.Test262.TemplateTags.Environment
#print axioms JsProof.Test262.TemplateTags.returned
#print axioms JsProof.Test262.TemplateTags.evaluate
#print axioms JsProof.Test262.TemplateTags.Evaluates
#print axioms JsProof.Test262.TemplateTags.evaluate_iff
#print axioms JsProof.Test262.TemplateTags.site
#print axioms JsProof.Test262.TemplateTags.Application
#print axioms JsProof.Test262.TemplateTags.Application.actual
#print axioms JsProof.Test262.TemplateTags.applyTag
#print axioms JsProof.Test262.TemplateTags.frame
#print axioms JsProof.Test262.TemplateTags.Applied
#print axioms JsProof.Test262.TemplateTags.apply_iff
#print axioms JsProof.Test262.TemplateTags.Applied.length
#print axioms JsProof.Test262.TemplateTags.Applied.count
#print axioms JsProof.Test262.TemplateTags.Arguments.Probe
#print axioms JsProof.Test262.TemplateTags.Arguments.Script
#print axioms JsProof.Test262.TemplateTags.Arguments.declared
#print axioms JsProof.Test262.TemplateTags.Arguments.ordinary
#print axioms JsProof.Test262.TemplateTags.Arguments.initial
#print axioms JsProof.Test262.TemplateTags.Arguments.installed
#print axioms JsProof.Test262.TemplateTags.Arguments.beginScript
#print axioms JsProof.Test262.TemplateTags.Arguments.reset
#print axioms JsProof.Test262.TemplateTags.Arguments.increment
#print axioms JsProof.Test262.TemplateTags.Arguments.increment_iff
#print axioms JsProof.Test262.TemplateTags.Arguments.owner
#print axioms JsProof.Test262.TemplateTags.Arguments.formals
#print axioms JsProof.Test262.TemplateTags.Arguments.target
#print axioms JsProof.Test262.TemplateTags.Arguments.prepared
#print axioms JsProof.Test262.TemplateTags.Arguments.compare
#print axioms JsProof.Test262.TemplateTags.Arguments.checkFormals
#print axioms JsProof.Test262.TemplateTags.Arguments.Agrees
#print axioms JsProof.Test262.TemplateTags.Arguments.compare_iff
#print axioms JsProof.Test262.TemplateTags.Arguments.Bound
#print axioms JsProof.Test262.TemplateTags.Arguments.checkFormals_iff
#print axioms JsProof.Test262.TemplateTags.Arguments.arityAndCalls
#print axioms JsProof.Test262.TemplateTags.Arguments.End
#print axioms JsProof.Test262.TemplateTags.Arguments.env
#print axioms JsProof.Test262.TemplateTags.Arguments.index
#print axioms JsProof.Test262.TemplateTags.Arguments.inspect
#print axioms JsProof.Test262.TemplateTags.Arguments.run
#print axioms JsProof.Test262.TemplateTags.Arguments.Ran
#print axioms JsProof.Test262.TemplateTags.Arguments.run_iff
#print axioms JsProof.Test262.TemplateTags.Arguments.Ran.arityCheck
#print axioms JsProof.Test262.TemplateTags.Arguments.Ran.valid
#print axioms JsProof.Test262.TemplateTags.Arguments.runBoth
#print axioms JsProof.Test262.TemplateTags.Arguments.Observed
#print axioms JsProof.Test262.TemplateTags.Arguments.both_iff
#print axioms JsProof.Test262.TemplateTags.Arguments.disjoint
#print axioms JsProof.Test262.TemplateTags.Receiver.globalId
#print axioms JsProof.Test262.TemplateTags.Receiver.home
#print axioms JsProof.Test262.TemplateTags.Receiver.deny
#print axioms JsProof.Test262.TemplateTags.Receiver.fromCall
#print axioms JsProof.Test262.TemplateTags.Receiver.bare
#print axioms JsProof.Test262.TemplateTags.Receiver.choose
#print axioms JsProof.Test262.TemplateTags.Receiver.lexical
#print axioms JsProof.Test262.TemplateTags.Receiver.unqualified
#print axioms JsProof.Test262.TemplateTags.Receiver.explicit
#print axioms JsProof.Test262.TemplateTags.Receiver.arrowFn
#print axioms JsProof.Test262.TemplateTags.Receiver.factory
#print axioms JsProof.Test262.TemplateTags.Receiver.close
#print axioms JsProof.Test262.TemplateTags.Receiver.built
#print axioms JsProof.Test262.TemplateTags.Receiver.names
#print axioms JsProof.Test262.TemplateTags.Receiver.clear
#print axioms JsProof.Test262.TemplateTags.Receiver.publish
#print axioms JsProof.Test262.TemplateTags.Receiver.before
#print axioms JsProof.Test262.TemplateTags.Receiver.env
#print axioms JsProof.Test262.TemplateTags.Receiver.pos
#print axioms JsProof.Test262.TemplateTags.Receiver.plain
#print axioms JsProof.Test262.TemplateTags.Receiver.Finished
#print axioms JsProof.Test262.TemplateTags.Receiver.call
#print axioms JsProof.Test262.TemplateTags.Receiver.Called
#print axioms JsProof.Test262.TemplateTags.Receiver.call_iff
#print axioms JsProof.Test262.TemplateTags.assign_read
#print axioms JsProof.Test262.TemplateTags.Receiver.Called.result
#print axioms JsProof.Test262.TemplateTags.Receiver.expected
#print axioms JsProof.Test262.TemplateTags.Receiver.pair
#print axioms JsProof.Test262.TemplateTags.Receiver.Pair
#print axioms JsProof.Test262.TemplateTags.Receiver.pair_iff
#print axioms JsProof.Test262.TemplateTags.Receiver.Pair.mode
#print axioms JsProof.Test262.TemplateTags.Receiver.memberVars
#print axioms JsProof.Test262.TemplateTags.Receiver.lit
#print axioms JsProof.Test262.TemplateTags.Receiver.slot
#print axioms JsProof.Test262.TemplateTags.Receiver.tag
#print axioms JsProof.Test262.TemplateTags.Receiver.record
#print axioms JsProof.Test262.TemplateTags.Receiver.created
#print axioms JsProof.Test262.TemplateTags.Receiver.member_layout
#print axioms JsProof.Test262.TemplateTags.Receiver.member
#print axioms JsProof.Test262.TemplateTags.Receiver.Member
#print axioms JsProof.Test262.TemplateTags.Receiver.member_iff
#print axioms JsProof.Test262.TemplateTags.Receiver.Member.reference
#print axioms JsProof.Test262.TemplateTags.Program
#print axioms JsProof.Test262.TemplateTags.Program.mode
#print axioms JsProof.Test262.TemplateTags.lex
#print axioms JsProof.Test262.TemplateTags.Read.same
#print axioms JsProof.Test262.TemplateTags.Read.finish
#print axioms JsProof.Test262.TemplateTags.Read.integer
#print axioms JsProof.Test262.TemplateTags.Read.expression
#print axioms JsProof.Test262.TemplateTags.Read.noSubstitution
#print axioms JsProof.Test262.TemplateTags.Read.expected
#print axioms JsProof.Test262.TemplateTags.Read.binding
#print axioms JsProof.Test262.TemplateTags.Read.comparisons
#print axioms JsProof.Test262.TemplateTags.Read.manyParams
#print axioms JsProof.Test262.TemplateTags.Read.introTag
#print axioms JsProof.Test262.TemplateTags.Read.probe
#print axioms JsProof.Test262.TemplateTags.Read.args
#print axioms JsProof.Test262.TemplateTags.Read.body
#print axioms JsProof.Test262.TemplateTags.Read.member
#print axioms JsProof.Test262.TemplateTags.Read.factory
#print axioms JsProof.Test262.TemplateTags.Read.assertion
#print axioms JsProof.Test262.TemplateTags.Read.clear
#print axioms JsProof.Test262.TemplateTags.Read.pair
#print axioms JsProof.Test262.TemplateTags.grammar
#print axioms JsProof.Test262.TemplateTags.check
#print axioms JsProof.Test262.TemplateTags.Effects
#print axioms JsProof.Test262.TemplateTags.present
#print axioms JsProof.Test262.TemplateTags.check_iff
#print axioms JsProof.Test262.TemplateTags.read
#print axioms JsProof.Test262.TemplateTags.read_iff
#print axioms JsProof.Test262.TemplateTags.Pass
#print axioms JsProof.Test262.TemplateTags.pass
#print axioms JsProof.Test262.TemplateTags.pass_both
#print axioms JsProof.Test262.TemplateTags.replay
#print axioms JsProof.Test262.TemplateTags.Tests.this_lexical
#print axioms JsProof.Test262.TemplateTags.Tests.mode_confusion
#print axioms JsProof.Test262.TemplateTags.Tests.bindings
#print axioms JsProof.Test262.TemplateTags.Tests.swapped
#print axioms JsProof.Test262.TemplateTags.Tests.missingCall
#print axioms JsProof.Test262.TemplateTags.Tests.ordinary
#print axioms JsProof.Test262.TemplateTags.Tests.memberRef
#print axioms JsProof.Test262.TemplateTags.Tests.trailing
