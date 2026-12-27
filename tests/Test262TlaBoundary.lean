import Test262TlaPass
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleAwait.Examples

private def accepts (source : String) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some p := parse ts | return false
  return check p

theorem reject_reserved : accepts "var await = 3; await 1;" = false := by kernel_rfl
theorem reject_unknown : accepts "await missing;" = false := by kernel_rfl
theorem reject_temporal : accepts "await x; let x;" = false := by kernel_rfl
theorem reject_frozen : accepts "const x = 1; for (x of [await 3]) { break; }" = false := by kernel_rfl
theorem reject_unhandled : accepts "const p = Promise.reject(1); await 1;" = false := by kernel_rfl
theorem reject_uncaught : accepts "await Promise.reject(2);" = false := by kernel_rfl
theorem reject_wrongRealm : accepts "let Promise = 3; await Promise.resolve(2);" = false := by kernel_rfl
theorem reject_notThenable : accepts "await { then() {} };" = false := by kernel_rfl
theorem reject_shadowed : accepts "let assert = 2; await 1;" = false := by kernel_rfl
theorem reject_equality : accepts "assert.sameValue(await [], []);" = false := by kernel_rfl
theorem reject_self : accepts "let x = await x;" = false := by kernel_rfl
theorem reject_factory : accepts "function f() { return\n function() {}; } export class C extends f(await 1) {}" = false := by kernel_rfl
theorem reject_fakeCtor : accepts "var f = 1; export class C extends f(await 1) {}" = false := by kernel_rfl
theorem reject_className : accepts "function f() { return function() {}; } export class C extends f(await C) {}" = false := by kernel_rfl
theorem reject_fakeResolve : accepts "await new Promise(function(r,j) { unknown(3); });" = false := by kernel_rfl
theorem reject_duplicateArgs : accepts "await new Promise(function(r,r) { r(3); });" = false := by kernel_rfl
theorem reject_lexicalConflict : accepts "var a; export let a = await 1;" = false := by kernel_rfl
theorem reject_varConflict : accepts "export var a = await 1; export var a = await 2;" = false := by kernel_rfl
theorem reject_inherited : accepts "export var { constructor = await 1 } = {};" = false := by kernel_rfl
theorem reject_tdzHead : accepts "let x = 1; for (let x of [await x]) { break; }" = false := by kernel_rfl
theorem reject_deleteUnreachable : accepts "if (false) { delete v; } await 1;" = false := by kernel_rfl
theorem reject_unterminated : accepts "if (true) { await 1;" = false := by kernel_rfl
theorem reject_nonTerminating : accepts "while (await true) { await 1; }" = false := by kernel_rfl
theorem reject_invalidFor : accepts "for await (var x in [await 1]) { break; }" = false := by kernel_rfl
theorem reject_numeric : accepts "await 01;" = false := by kernel_rfl
theorem reject_adjacent : accepts "await 1await 2;" = false := by kernel_rfl
theorem reject_pattern : accepts "await /1/g;" = false := by kernel_rfl
theorem reject_template : accepts "await `${1}`;" = false := by kernel_rfl
theorem reject_comment : accepts "await 1; // bad\u2028 throw 1;" = false := by kernel_rfl
theorem reject_throwNewline : accepts "try { throw\nawait 1; } catch (e) {}" = false := by kernel_rfl
theorem reject_blockExport : accepts "{ export let a = await 1; }" = false := by kernel_rfl
theorem reject_mixed : accepts "import 'a'; await 2;" = false := by kernel_rfl
theorem reject_extra : accepts "await 1; @" = false := by kernel_rfl
theorem reject_regular : accepts "var x = 1;" = false := by kernel_rfl
theorem reject_duplicateDefault : accepts "export default await 1; export default await 2;" = false := by kernel_rfl
theorem reject_functionReturn : accepts "await function() {return 1;};" = false := by kernel_rfl

#print axioms JsProof.Test262.ModuleAwait.Examples.reject_reserved
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_unknown
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_temporal
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_frozen
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_unhandled
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_uncaught
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_wrongRealm
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_notThenable
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_shadowed
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_equality
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_self
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_factory
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_fakeCtor
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_className
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_fakeResolve
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_duplicateArgs
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_lexicalConflict
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_varConflict
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_inherited
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_tdzHead
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_deleteUnreachable
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_unterminated
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_nonTerminating
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_invalidFor
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_numeric
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_adjacent
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_pattern
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_template
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_comment
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_throwNewline
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_blockExport
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_mixed
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_extra
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_regular
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_duplicateDefault
#print axioms JsProof.Test262.ModuleAwait.Examples.reject_functionReturn

end JsProof.Test262.ModuleAwait.Examples
