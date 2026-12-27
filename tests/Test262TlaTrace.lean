import Test262TlaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleAwait.Examples

private def turns (source : String) : Option (List Turn) := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  let (.fulfilled (.scalar .undef),w) ← execute p | none
  return w.clock.history.map Prod.fst

theorem nested : turns r#"await await await 1;"# =
    some [.expression,.expression,.expression,.moduleDone] := by kernel_rfl
theorem firstRejection : turns r#"try { await await Promise.reject(1); } catch (e) { await e; }"# =
    some [.expression,.expression,.moduleDone] := by kernel_rfl
theorem deadBranch : turns r#"if (await 0) { await Promise.reject(1); }"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem emptyTurn : turns r#"if (false) { await 1; }"# =
    some [.moduleDone] := by kernel_rfl
theorem whileFalse : turns r#"while (await null) { await 1; break; }"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem loopBreak : turns r#"for (await 1; await true; await 2) { await 3; break; }"# =
    some [.expression,.expression,.expression,.moduleDone] := by kernel_rfl
theorem asyncBreak : turns r#"for await (var v of [await 7]) { await v; break; }"# =
    some [.expression,.unwrap,.next,.expression,.close,.moduleDone] := by kernel_rfl
theorem syncBreak : turns r#"for (let v of [await 7]) { await v; break; }"# =
    some [.expression,.expression,.moduleDone] := by kernel_rfl
theorem asyncThrow : turns r#"try { for await (let v of [7]) { throw await v; break; } } catch (e) { await e; }"# =
    some [.unwrap,.next,.expression,.close,.expression,.moduleDone] := by kernel_rfl
theorem nextThrow : turns r#"try { for await (const v of [Promise.reject(1)]) { await 1; break; } } catch (e) { await e; }"# =
    some [.unwrap,.next,.expression,.moduleDone] := by kernel_rfl
theorem finallyAfterCatch : turns r#"try { await Promise.reject(1); } catch(e) { await e; } finally { await 2; }"# =
    some [.expression,.expression,.expression,.moduleDone] := by kernel_rfl
theorem finallyNormal : turns r#"try { await 2; } catch(e) { await e; } finally { await 3; }"# =
    some [.expression,.expression,.moduleDone] := by kernel_rfl
theorem unary : turns r#"typeof await this; void await undefined;"# =
    some [.expression,.expression,.moduleDone] := by kernel_rfl
theorem anonymous : turns r#"function f() { return function() {}; } export default class extends f(await 3) {}"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem beforeDeclaration : turns r#"assert.sameValue(await v, undefined); var v;"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem computedDefault : turns r#"export var { x = await 3 } = {};"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem defaultExport : turns r#"export default await 3;"# =
    some [.expression,.moduleDone] := by kernel_rfl
theorem alias : turns r#"const p = Promise.resolve(4); await p; await p;"# =
    some [.expression,.expression,.moduleDone] := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwait.Examples.nested
#print axioms JsProof.Test262.ModuleAwait.Examples.firstRejection
#print axioms JsProof.Test262.ModuleAwait.Examples.deadBranch
#print axioms JsProof.Test262.ModuleAwait.Examples.emptyTurn
#print axioms JsProof.Test262.ModuleAwait.Examples.whileFalse
#print axioms JsProof.Test262.ModuleAwait.Examples.loopBreak
#print axioms JsProof.Test262.ModuleAwait.Examples.asyncBreak
#print axioms JsProof.Test262.ModuleAwait.Examples.syncBreak
#print axioms JsProof.Test262.ModuleAwait.Examples.asyncThrow
#print axioms JsProof.Test262.ModuleAwait.Examples.nextThrow
#print axioms JsProof.Test262.ModuleAwait.Examples.finallyAfterCatch
#print axioms JsProof.Test262.ModuleAwait.Examples.finallyNormal
#print axioms JsProof.Test262.ModuleAwait.Examples.unary
#print axioms JsProof.Test262.ModuleAwait.Examples.anonymous
#print axioms JsProof.Test262.ModuleAwait.Examples.beforeDeclaration
#print axioms JsProof.Test262.ModuleAwait.Examples.computedDefault
#print axioms JsProof.Test262.ModuleAwait.Examples.defaultExport
#print axioms JsProof.Test262.ModuleAwait.Examples.alias

end JsProof.Test262.ModuleAwait.Examples
