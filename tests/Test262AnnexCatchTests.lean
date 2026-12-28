import Test262AnnexCatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexCatch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def localProgram (header expected : String) :=
  "var before,during,after;try{throw 'z';}catch(err){before=err;for(var err " ++ header ++
  "){during=err;}after=err;}assert.sameValue(before,'z');assert.sameValue(during," ++
  expected ++ ",'read inside');assert.sameValue(after," ++ expected ++ ");"

def shadowed (param decl expected : String) :=
  "function capturedFoo(){return foo};foo='global';try{throw new Error();}catch(" ++
  param ++ "){" ++ decl ++ " foo='local';}assert.sameValue(capturedFoo(),'" ++ expected ++ "');"

theorem outer : accepted (shadowed "foo" "var" "global") = true := by kernel_rfl
theorem same_inside : accepted (localProgram "of [9]" "9") = true := by kernel_rfl

theorem named : accepted (localProgram "in {propertyName:null}" "'propertyName'") = true :=
  by kernel_rfl
theorem stale : accepted (localProgram "of [9]" "'z'") = false := by kernel_rfl
theorem wrong_outer : accepted (shadowed "foo" "var" "local") = false := by kernel_rfl
theorem pattern : accepted (shadowed "{foo}" "var" "global") = false := by kernel_rfl
theorem lexical : accepted (shadowed "foo" "let" "global") = false := by kernel_rfl
theorem other_name : accepted (shadowed "other" "var" "global") = false := by kernel_rfl
theorem unbounded : accepted
    (localProgram "='first';err!=='stop';err='next'" "'first'") = false := by kernel_rfl
theorem extra : accepted (shadowed "foo" "var" "global" ++ "foo='next';") = false :=
  by kernel_rfl

end JsProof.Test262.AnnexCatch.Tests

#print axioms JsProof.Test262.AnnexCatch.updated
#print axioms JsProof.Test262.AnnexCatch.write_local
#print axioms JsProof.Test262.AnnexCatch.declare
#print axioms JsProof.Test262.AnnexCatch.catch_initializer
#print axioms JsProof.Test262.AnnexCatch.caught
#print axioms JsProof.Test262.AnnexCatch.stringValue
#print axioms JsProof.Test262.AnnexCatch.Redeclared
#print axioms JsProof.Test262.AnnexCatch.outer
#print axioms JsProof.Test262.AnnexCatch.inspect
#print axioms JsProof.Test262.AnnexCatch.simple
#print axioms JsProof.Test262.AnnexCatch.outer_retained
#print axioms JsProof.Test262.AnnexCatch.properties
#print axioms JsProof.Test262.AnnexCatch.enumerate
#print axioms JsProof.Test262.AnnexCatch.enumerated
#print axioms JsProof.Test262.AnnexCatch.unique_key
#print axioms JsProof.Test262.AnnexCatch.array
#print axioms JsProof.Test262.AnnexCatch.pulled
#print axioms JsProof.Test262.AnnexCatch.save
#print axioms JsProof.Test262.AnnexCatch.iteration
#print axioms JsProof.Test262.AnnexCatch.current
#print axioms JsProof.Test262.AnnexCatch.visitArray
#print axioms JsProof.Test262.AnnexCatch.exactly_once
#print axioms JsProof.Test262.AnnexCatch.Kind
#print axioms JsProof.Test262.AnnexCatch.counted
#print axioms JsProof.Test262.AnnexCatch.visitCounted
#print axioms JsProof.Test262.AnnexCatch.count_iff
#print axioms JsProof.Test262.AnnexCatch.visit
#print axioms JsProof.Test262.AnnexCatch.body
#print axioms JsProof.Test262.AnnexCatch.initial
#print axioms JsProof.Test262.AnnexCatch.enterLoop
#print axioms JsProof.Test262.AnnexCatch.entered
#print axioms JsProof.Test262.AnnexCatch.LoopCase
#print axioms JsProof.Test262.AnnexCatch.Program
#print axioms JsProof.Test262.AnnexCatch.values
#print axioms JsProof.Test262.AnnexCatch.expect
#print axioms JsProof.Test262.AnnexCatch.reading
#print axioms JsProof.Test262.AnnexCatch.test
#print axioms JsProof.Test262.AnnexCatch.Post
#print axioms JsProof.Test262.AnnexCatch.test_iff
#print axioms JsProof.Test262.AnnexCatch.check
#print axioms JsProof.Test262.AnnexCatch.Observed
#print axioms JsProof.Test262.AnnexCatch.check_iff
#print axioms JsProof.Test262.AnnexCatch.lex
#print axioms JsProof.Test262.AnnexCatch.Reader
#print axioms JsProof.Test262.AnnexCatch.literal
#print axioms JsProof.Test262.AnnexCatch.assertion
#print axioms JsProof.Test262.AnnexCatch.observation
#print axioms JsProof.Test262.AnnexCatch.header
#print axioms JsProof.Test262.AnnexCatch.loops
#print axioms JsProof.Test262.AnnexCatch.capture
#print axioms JsProof.Test262.AnnexCatch.ordinary
#print axioms JsProof.Test262.AnnexCatch.parse
#print axioms JsProof.Test262.AnnexCatch.Pass
#print axioms JsProof.Test262.AnnexCatch.pass_both
#print axioms JsProof.Test262.AnnexCatch.replay
#print axioms JsProof.Test262.AnnexCatch.Tests.outer
#print axioms JsProof.Test262.AnnexCatch.Tests.same_inside
#print axioms JsProof.Test262.AnnexCatch.Tests.named
#print axioms JsProof.Test262.AnnexCatch.Tests.stale
#print axioms JsProof.Test262.AnnexCatch.Tests.wrong_outer
#print axioms JsProof.Test262.AnnexCatch.Tests.pattern
#print axioms JsProof.Test262.AnnexCatch.Tests.lexical
#print axioms JsProof.Test262.AnnexCatch.Tests.other_name
#print axioms JsProof.Test262.AnnexCatch.Tests.unbounded
#print axioms JsProof.Test262.AnnexCatch.Tests.extra
