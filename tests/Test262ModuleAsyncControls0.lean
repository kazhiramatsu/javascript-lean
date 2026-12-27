import Test262ModuleAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync.Controls0

private def probe (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  let p ← parse ts
  let (r,w) ← run p (initial (p.collect {}))
  match r with
  | .rejected _ =>
    guard (w.failures == 1 && w.reports.isEmpty)
    return false
  | .fulfilled _ =>
    let t ← finish w
    guard (accepted t)
    return true

theorem moduleThis : probe r#"assert.sameValue(await this, undefined); $DONE();"# = some true := by kernel_rfl
theorem moduleThisWrong : probe r#"assert.sameValue(await this, null); $DONE();"# = some false := by kernel_rfl
theorem inert : probe r#"var thing = { then: 4 }; assert.sameValue(await thing, thing); $DONE();"# = some true := by kernel_rfl
theorem inertWrong : probe r#"var thing = { then: 4 }; assert.sameValue(await thing, {}); $DONE();"# = some false := by kernel_rfl
theorem job : probe r#"var arg = 7; var t = { then: function(a,b){ a(arg); } }; var p = Promise.resolve(t); arg = 8; assert.sameValue(await p, 8); $DONE();"# = some true := by kernel_rfl
theorem jobWrong : probe r#"var arg = 7; var t = { then: function(a,b){ a(arg); } }; var p = Promise.resolve(t); arg = 8; assert.sameValue(await p, 7); $DONE();"# = some false := by kernel_rfl
theorem methodReject : probe r#"var t = { then: function(a,b){ b(9); } }; var x; try { await t; } catch (e) { x = e; } assert.sameValue(x, 9); $DONE();"# = some true := by kernel_rfl
theorem methodRejectWrong : probe r#"var t = { then: function(a,b){ b(9); } }; var x; try { await t; } catch (e) { x = e; } assert.sameValue(x, undefined); $DONE();"# = some false := by kernel_rfl
theorem abrupt : probe r#"var v = {}; var t = { then: function(a,b){ throw v; } }; var x; try { await t; } catch (e) { x = e; } assert.sameValue(x, v); $DONE();"# = some true := by kernel_rfl
theorem abruptWrong : probe r#"var v = {}; var t = { then: function(a,b){ throw v; } }; var x; try { await t; } catch (e) { x = e; } assert.sameValue(x, {}); $DONE();"# = some false := by kernel_rfl
theorem executor : probe r#"var x = await new Promise(function(f,g){ f(11); }); assert.sameValue(x, 11); $DONE();"# = some true := by kernel_rfl
theorem executorWrong : probe r#"var x = await new Promise(function(f,g){ f(11); }); assert.sameValue(x, 12); $DONE();"# = some false := by kernel_rfl
theorem executorFail : probe r#"var x; try { await new Promise(function(a,b){ b(15); }); } catch (e) { x = e; } assert.sameValue(x, 15); $DONE();"# = some true := by kernel_rfl
theorem executorFailWrong : probe r#"var x; try { await new Promise(function(a,b){ b(15); }); } catch (e) { x = e; } assert.sameValue(x, 14); $DONE();"# = some false := by kernel_rfl
theorem inspect : probe r#"assert.sameValue((new (await Map)).size, 0); $DONE();"# = some true := by kernel_rfl
theorem inspectWrong : probe r#"assert.sameValue((new (await Map)).size, 1); $DONE();"# = some false := by kernel_rfl
theorem getter : probe r#"var x = 3; var o = { get v() { x += 4; } }; void await o.v; assert.sameValue(x, 7); $DONE();"# = some true := by kernel_rfl
theorem getterWrong : probe r#"var x = 3; var o = { get v() { x += 4; } }; void await o.v; assert.sameValue(x, 3); $DONE();"# = some false := by kernel_rfl
theorem literal : probe r#"var x = 0; var o = { get v(){ x += 1; } }; await /o.v/g; assert.sameValue(x, 0); $DONE();"# = some true := by kernel_rfl
theorem literalWrong : probe r#"var x = 0; var o = { get v(){ x += 1; } }; await /o.v/g; assert.sameValue(x, 1); $DONE();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAsync.Controls0.moduleThis
#print axioms JsProof.Test262.ModuleAsync.Controls0.moduleThisWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.inert
#print axioms JsProof.Test262.ModuleAsync.Controls0.inertWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.job
#print axioms JsProof.Test262.ModuleAsync.Controls0.jobWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.methodReject
#print axioms JsProof.Test262.ModuleAsync.Controls0.methodRejectWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.abrupt
#print axioms JsProof.Test262.ModuleAsync.Controls0.abruptWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.executor
#print axioms JsProof.Test262.ModuleAsync.Controls0.executorWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.executorFail
#print axioms JsProof.Test262.ModuleAsync.Controls0.executorFailWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.inspect
#print axioms JsProof.Test262.ModuleAsync.Controls0.inspectWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.getter
#print axioms JsProof.Test262.ModuleAsync.Controls0.getterWrong
#print axioms JsProof.Test262.ModuleAsync.Controls0.literal
#print axioms JsProof.Test262.ModuleAsync.Controls0.literalWrong

end JsProof.Test262.ModuleAsync.Controls0
