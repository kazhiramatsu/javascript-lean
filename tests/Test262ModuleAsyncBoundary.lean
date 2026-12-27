import Test262ModuleAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync.Boundary

private def accepts (source : String) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some p := parse ts | return false
  return check p

theorem reject_missing : accepts "await 2;" = false := by kernel_rfl
theorem reject_duplicate : accepts "await 3; $DONE(); $DONE();" = false := by kernel_rfl
theorem reject_after : accepts "$DONE(); await Promise.reject(3);" = false := by kernel_rfl
theorem reject_failed : accepts "await 0; $DONE('bad');" = false := by kernel_rfl
theorem reject_suppressed : accepts "try { assert.sameValue(await 3,4); } catch (e) { $DONE(); }" = false := by kernel_rfl
theorem reject_unhandled : accepts "var p = Promise.reject(1); await 0; $DONE();" = false := by kernel_rfl
theorem reject_noSuspension : accepts "var x = 1; $DONE();" = false := by kernel_rfl
theorem reject_trailing : accepts "await 0; $DONE(); call();" = false := by kernel_rfl
theorem reject_promiseShadow : accepts "var Promise = {}; await 1; $DONE();" = false := by kernel_rfl
theorem reject_handlerShadow : accepts "var x; try { await 1; } catch(x) { $DONE(); } $DONE();" = false := by kernel_rfl
theorem reject_parameter : accepts "var t = { then: function(a,b){ a(a); } }; await t; $DONE();" = false := by kernel_rfl
theorem reject_repeated : accepts "var t = { then: function(a,a){ a(5); } }; await t; $DONE();" = false := by kernel_rfl
theorem reject_thenGetter : accepts "var x = 0; var o = { get then(){ x += 1; } }; await o; $DONE();" = false := by kernel_rfl
theorem reject_closure : accepts "var t; try { await Promise.reject(1); } catch(e) { t = {then:function(a,b){ a(e); }}; } await t; $DONE();" = false := by kernel_rfl
theorem reject_unresolved : accepts "await missing; $DONE();" = false := by kernel_rfl
theorem reject_hostile : accepts "var o = { then:function(a,b){ a(o); } }; await o; $DONE();" = false := by kernel_rfl
theorem reject_throwLine : accepts "var t = { then: function(a,b) { throw /*\n*/ 2; } }; await t; $DONE();" = false := by kernel_rfl
theorem reject_arrowLine : accepts "await Promise.resolve(4).then(x\n=> x * 1); $DONE();" = false := by kernel_rfl
theorem reject_returnLine : accepts "function f() { return\n 5; } await f(); $DONE();" = false := by kernel_rfl
theorem reject_missingSemi : accepts "var x = {} var y = 1; await x; $DONE();" = false := by kernel_rfl
theorem reject_assignmentRhs : accepts "var x; x = await 1; x = x + 1; $DONE();" = false := by kernel_rfl
theorem reject_duplicateBinding : accepts "function f() { return 1; } var f; await 0; $DONE();" = false := by kernel_rfl
theorem reject_unsupportedBody : accepts "var t = { then: function(a,b){ a(1); b(3); } }; await t; $DONE();" = false := by kernel_rfl
theorem reject_hiddenSyntax : accepts "if (await false) { var this; } $DONE();" = false := by kernel_rfl
theorem reject_badInspect : accepts "assert.sameValue((new (await Number)).size,0); $DONE();" = false := by kernel_rfl
theorem reject_throwAssignment : accepts "var x; try { x = await Promise.reject(3); } catch (e) { assert.sameValue(x, 3); } $DONE();" = false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_missing
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_duplicate
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_after
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_failed
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_suppressed
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_unhandled
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_noSuspension
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_trailing
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_promiseShadow
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_handlerShadow
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_parameter
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_repeated
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_thenGetter
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_closure
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_unresolved
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_hostile
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_throwLine
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_arrowLine
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_returnLine
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_missingSemi
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_assignmentRhs
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_duplicateBinding
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_unsupportedBody
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_hiddenSyntax
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_badInspect
#print axioms JsProof.Test262.ModuleAsync.Boundary.reject_throwAssignment

end JsProof.Test262.ModuleAsync.Boundary
