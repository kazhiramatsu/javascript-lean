import Test262ModuleAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync.Controls1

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

theorem chain : probe r#"var v = await Promise.resolve(3).then(x => x * 2).then(x => x * 3); assert.sameValue(v, 18); $DONE();"# = some true := by kernel_rfl
theorem chainWrong : probe r#"var v = await Promise.resolve(3).then(x => x * 2).then(x => x * 3); assert.sameValue(v, 6); $DONE();"# = some false := by kernel_rfl
theorem declaration : probe r#"await function f() { return 8; }; assert.sameValue(f(), 9); function f() { return 9; } $DONE();"# = some true := by kernel_rfl
theorem declarationWrong : probe r#"await function f() { return 8; }; assert.sameValue(f(), 8); function f() { return 9; } $DONE();"# = some false := by kernel_rfl
theorem sym : probe r#"var s = Symbol(); var x; try { await Promise.reject(s); } catch (e) { x = e; } assert.sameValue(x, s); $DONE();"# = some true := by kernel_rfl
theorem symWrong : probe r#"var s = Symbol(); var x; try { await Promise.reject(s); } catch (e) { x = e; } assert.sameValue(x, Symbol()); $DONE();"# = some false := by kernel_rfl
theorem abruptObject : probe r#"var err = new Test262Error(); var caught; try { await Promise.reject(err); } catch (e) { caught = e; } assert.sameValue(caught, err); $DONE();"# = some true := by kernel_rfl
theorem abruptObjectWrong : probe r#"var err = new Test262Error(); var caught; try { await Promise.reject(err); } catch (e) { caught = e; } assert.sameValue(caught, new Test262Error()); $DONE();"# = some false := by kernel_rfl
theorem nan : probe r#"assert.sameValue(await NaN, NaN); $DONE();"# = some true := by kernel_rfl
theorem nanWrong : probe r#"assert.sameValue(await NaN, 0); $DONE();"# = some false := by kernel_rfl
theorem branch : probe r#"var p = Promise.resolve(false); var n = 1; if (await p) { n += 5; } else { n += 2; } assert.sameValue(n, 3); $DONE();"# = some true := by kernel_rfl
theorem branchWrong : probe r#"var p = Promise.resolve(false); var n = 1; if (await p) { n += 5; } else { n += 2; } assert.sameValue(n, 6); $DONE();"# = some false := by kernel_rfl
theorem nested : probe r#"var x = { then: 0 }; assert.sameValue(await await x, x); $DONE();"# = some true := by kernel_rfl
theorem nestedWrong : probe r#"var x = { then: 0 }; assert.sameValue(await await x, 0); $DONE();"# = some false := by kernel_rfl
theorem identity : probe r#"var s = Symbol(); assert.notSameValue(await s, Symbol()); $DONE();"# = some true := by kernel_rfl
theorem identityWrong : probe r#"var s = Symbol(); assert.notSameValue(await s, s); $DONE();"# = some false := by kernel_rfl
theorem discard : probe r#"var x = 1; assert.sameValue(await void x, undefined); $DONE();"# = some true := by kernel_rfl
theorem discardWrong : probe r#"var x = 1; assert.sameValue(await void x, 1); $DONE();"# = some false := by kernel_rfl
theorem hoist : probe r#"var p = Promise.resolve(2); await p; assert.sameValue(n, undefined); var n = 3; $DONE();"# = some true := by kernel_rfl
theorem hoistWrong : probe r#"var p = Promise.resolve(2); await p; assert.sameValue(n, 3); var n = 3; $DONE();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAsync.Controls1.chain
#print axioms JsProof.Test262.ModuleAsync.Controls1.chainWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.declaration
#print axioms JsProof.Test262.ModuleAsync.Controls1.declarationWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.sym
#print axioms JsProof.Test262.ModuleAsync.Controls1.symWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.abruptObject
#print axioms JsProof.Test262.ModuleAsync.Controls1.abruptObjectWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.nan
#print axioms JsProof.Test262.ModuleAsync.Controls1.nanWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.branch
#print axioms JsProof.Test262.ModuleAsync.Controls1.branchWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.nested
#print axioms JsProof.Test262.ModuleAsync.Controls1.nestedWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.identity
#print axioms JsProof.Test262.ModuleAsync.Controls1.identityWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.discard
#print axioms JsProof.Test262.ModuleAsync.Controls1.discardWrong
#print axioms JsProof.Test262.ModuleAsync.Controls1.hoist
#print axioms JsProof.Test262.ModuleAsync.Controls1.hoistWrong

end JsProof.Test262.ModuleAsync.Controls1
