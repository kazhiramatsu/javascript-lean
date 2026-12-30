import Test262SmArrayTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmArrayTarget.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Constructed heap 11 4 none := constructed installed proxy_read (by decide)
example : (image 13 1).prototype ≠ (image 4 1).prototype :=
  (preserved_new_target (n:=some 1) (by decide)).2.2

example : inspect "var invoke = new Proxy(Array, {}); new invoke();" = some true := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {}); new invoke(7);" = some true := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {}); new invoke(4294967296);" = some false := by kernel_rfl
example : inspect "var invoke = new Proxy(Object, {}); new invoke();" = none := by kernel_rfl
example : inspect "var Proxy = new Proxy(Array, {}); new Proxy();" = none := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {get: 1}); new invoke();" = none := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {}); new wrong();" = none := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {}); new invoke(1,2);" = none := by kernel_rfl
example : inspect "var invoke = new Proxy(Array, {}); new invoke();7;" = none := by kernel_rfl
example : inspect "var Q = new Proxy(Array, []); new Q();" = none := by kernel_rfl


end JsProof.Test262.SmArrayTarget.Tests

#print axioms JsProof.Test262.SmArrayTarget.arrayPrototype
#print axioms JsProof.Test262.SmArrayTarget.builtin
#print axioms JsProof.Test262.SmArrayTarget.start
#print axioms JsProof.Test262.SmArrayTarget.realm
#print axioms JsProof.Test262.SmArrayTarget.args
#print axioms JsProof.Test262.SmArrayTarget.size
#print axioms JsProof.Test262.SmArrayTarget.image
#print axioms JsProof.Test262.SmArrayTarget.contents
#print axioms JsProof.Test262.SmArrayTarget.layout
#print axioms JsProof.Test262.SmArrayTarget.Lookup
#print axioms JsProof.Test262.SmArrayTarget.create
#print axioms JsProof.Test262.SmArrayTarget.Allocated
#print axioms JsProof.Test262.SmArrayTarget.create_ok
#print axioms JsProof.Test262.SmArrayTarget.handler
#print axioms JsProof.Test262.SmArrayTarget.heap
#print axioms JsProof.Test262.SmArrayTarget.links
#print axioms JsProof.Test262.SmArrayTarget.method
#print axioms JsProof.Test262.SmArrayTarget.query
#print axioms JsProof.Test262.SmArrayTarget.read
#print axioms JsProof.Test262.SmArrayTarget.machine
#print axioms JsProof.Test262.SmArrayTarget.Installed
#print axioms JsProof.Test262.SmArrayTarget.installed
#print axioms JsProof.Test262.SmArrayTarget.forwarded
#print axioms JsProof.Test262.SmArrayTarget.delegated
#print axioms JsProof.Test262.SmArrayTarget.underlying
#print axioms JsProof.Test262.SmArrayTarget.proxy_read
#print axioms JsProof.Test262.SmArrayTarget.alternate
#print axioms JsProof.Test262.SmArrayTarget.alternate_read
#print axioms JsProof.Test262.SmArrayTarget.resultHeap
#print axioms JsProof.Test262.SmArrayTarget.Constructed
#print axioms JsProof.Test262.SmArrayTarget.constructed
#print axioms JsProof.Test262.SmArrayTarget.preserved_new_target
#print axioms JsProof.Test262.SmArrayTarget.no_spurious_result
#print axioms JsProof.Test262.SmArrayTarget.lex
#print axioms JsProof.Test262.SmArrayTarget.Program
#print axioms JsProof.Test262.SmArrayTarget.parse
#print axioms JsProof.Test262.SmArrayTarget.lookup
#print axioms JsProof.Test262.SmArrayTarget.approved
#print axioms JsProof.Test262.SmArrayTarget.Runs
#print axioms JsProof.Test262.SmArrayTarget.approved_iff
#print axioms JsProof.Test262.SmArrayTarget.Pass
#print axioms JsProof.Test262.SmArrayTarget.verified
#print axioms JsProof.Test262.SmArrayTarget.Pass.replay
