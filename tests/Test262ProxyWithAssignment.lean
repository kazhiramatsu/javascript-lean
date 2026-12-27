import Test262ProxyWith
import Test262Reflexivity

/-!
Additional synthetic diagnostic. No entry in the Test262 manifest.
ECMA-262 (2025) §13.15.2 resolves the left reference before reading
the right. Both names are absent from the object environment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem assignment_order {s t u : World} {scope : Scope} {strict}
    {x : String} {a : Atom} {ref : Reference} {v : V}
    (left : (resolve x scope).run s = some (.normal ref,t))
    (right : (value scope strict a).run t = some (.normal v,u)) :
    (operation scope strict (.store x a)).run s = (RefWrite strict ref v).run u := by
  rw [operation,chain_normal left,chain_normal right]

theorem assignment_left_fault {s t : World} {scope : Scope} {strict}
    {x : String} {a : Atom} {e : Fault}
    (left : (resolve x scope).run s = some (.abrupt e,t)) :
    (operation scope strict (.store x a)).run s = some (.abrupt e,t) := by
  rw [operation]; exact chain_abrupt left

def orderSource := "var saved;var p=new Proxy({}, {has:function(t,k){saved=k;return false;}});var z=0;var x=5;with(p){z=x;}assert.sameValue(saved,\"x\");assert.sameValue(z,5);"
def orderCheck : Bool :=
  match lexAll orderSource with
  | .error _ => false
  | .ok ts => (parse ts).any fun p => p.check .plain

theorem order_sample : orderCheck = true := by kernel_rfl
#print axioms JsProof.Test262.ProxyWith.assignment_order
#print axioms JsProof.Test262.ProxyWith.assignment_left_fault
#print axioms JsProof.Test262.ProxyWith.order_sample
end JsProof.Test262.ProxyWith
