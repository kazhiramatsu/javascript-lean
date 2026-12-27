import Test262WithScopeTailSafety
import Test262Reflexivity

/-!
Synthetic source checks and trust audit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTail
open Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open WithScope (Atom Stmt Program Cell Cells World Loop Machine Stack
  step strictEqual Condition Event Place Sink Right)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.WithScopeTail.cursor
#print axioms JsProof.Test262.WithScopeTail.pause
#print axioms JsProof.Test262.WithScopeTail.Reaches
#print axioms JsProof.Test262.WithScopeTail.removed
#print axioms JsProof.Test262.WithScopeTail.prepare
#print axioms JsProof.Test262.WithScopeTail.survivors
#print axioms JsProof.Test262.WithScopeTail.Once
#print axioms JsProof.Test262.WithScopeTail.Schedule
#print axioms JsProof.Test262.WithScopeTail.context
#print axioms JsProof.Test262.WithScopeTail.Context.write
#print axioms JsProof.Test262.WithScopeTail.Context.choose
#print axioms JsProof.Test262.WithScopeTail.Context.emit
#print axioms JsProof.Test262.WithScopeTail.Context.compile
#print axioms JsProof.Test262.WithScopeTail.latest
#print axioms JsProof.Test262.WithScopeTail.coherent
#print axioms JsProof.Test262.WithScopeTail.Plan.lookup
#print axioms JsProof.Test262.WithScopeTail.value
#print axioms JsProof.Test262.WithScopeTail.compare
#print axioms JsProof.Test262.WithScopeTail.observe
#print axioms JsProof.Test262.WithScopeTail.Plan.check
#print axioms JsProof.Test262.WithScopeTail.select
#print axioms JsProof.Test262.WithScopeTail.check
#print axioms JsProof.Test262.WithScopeTail.Plan.Success
#print axioms JsProof.Test262.WithScopeTail.Success
#print axioms JsProof.Test262.WithScopeTail.Pass
#print axioms JsProof.Test262.WithScopeTail.Context.Safe
#print axioms JsProof.Test262.WithScopeTail.cursor_exact
#print axioms JsProof.Test262.WithScopeTail.pause_exact
#print axioms JsProof.Test262.WithScopeTail.for_all
#print axioms JsProof.Test262.WithScopeTail.missing
#print axioms JsProof.Test262.WithScopeTail.unique
#print axioms JsProof.Test262.WithScopeTail.Schedule.exactly
#print axioms JsProof.Test262.WithScopeTail.Schedule.omitted
#print axioms JsProof.Test262.WithScopeTail.prepared
#print axioms JsProof.Test262.WithScopeTail.visit
#print axioms JsProof.Test262.WithScopeTail.transferable
#print axioms JsProof.Test262.WithScopeTail.generated
#print axioms JsProof.Test262.WithScopeTail.provides
#print axioms JsProof.Test262.WithScopeTail.latest_member
#print axioms JsProof.Test262.WithScopeTail.no_read
#print axioms JsProof.Test262.WithScopeTail.order_independent
#print axioms JsProof.Test262.WithScopeTail.any_iff
#print axioms JsProof.Test262.WithScopeTail.value_stable
#print axioms JsProof.Test262.WithScopeTail.comparison_stable
#print axioms JsProof.Test262.WithScopeTail.observations_stable
#print axioms JsProof.Test262.WithScopeTail.reads_stable
#print axioms JsProof.Test262.WithScopeTail.Plan.all_orders
#print axioms JsProof.Test262.WithScopeTail.checked
#print axioms JsProof.Test262.WithScopeTail.pass
#print axioms JsProof.Test262.WithScopeTail.no_strict
#print axioms JsProof.Test262.WithScopeTail.write_safe
#print axioms JsProof.Test262.WithScopeTail.emit_safe
#print axioms JsProof.Test262.WithScopeTail.projection_safe
#print axioms JsProof.Test262.WithScopeTail.last_not_required

namespace Tests

def accepts (body : String) : Bool :=
  match WithScope.lexAll body with
  | .error _ => false
  | .ok ts => (WithScope.parse ts).any check

-- Order-independent checks, including deletion of an unvisited key.
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(a,2);assert.sameValue(b,3);" = true := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};for(var k in t){with(t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(gone,true);assert.sameValue(t.x,undefined);" = true := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete y;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(a,0);assert.sameValue(b,3);assert.sameValue(t.y,undefined);" = true := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y')z=3;}}assert.sameValue(a,2);assert.sameValue(b,3);" = true := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='z')a=2;}}assert.sameValue(a,2);assert.sameValue(b,3);" = true := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(a,2);assert.sameValue(b,3);" = true := by kernel_rfl

-- Incorrect trailing observations.
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(a,3);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete y;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(a,2);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;}}if(t.x===undefined){throw new Test262Error('deleted');}" = false := by kernel_rfl

-- Conflicting effects, an observable index and unsupported edits.
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='z')a=3;}}assert.sameValue(b,3);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;}}assert.sameValue(k,'z');" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='z')k='changed';}}assert.sameValue(a,2);assert.sameValue(b,3);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};for(var k in t){with(t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y')t=2;}}assert.sameValue(a,2);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y')z=4;}}assert.sameValue(a,2);assert.sameValue(b,3);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y')b=a;}}assert.sameValue(a,2);assert.sameValue(b,3);" = false := by kernel_rfl
example : accepts "var a=0;var b=0;var t={x:1,y:2,z:3};with(t){for(var k in t){if(k==='x'){var gone=delete x;}if(k==='y')a=y;if(k==='z')b=z;if(k==='y'){gone=delete z;}}}assert.sameValue(a,2);assert.sameValue(b,3);" = false := by kernel_rfl
example : accepts "var t={a:1};with(t){for(var k in t){var gone=delete a;}}assert.sameValue(t.a,undefined);" = false := by kernel_rfl
example : accepts "var t={a:1};with(t){for(var k in t){var seen=k;}}assert.sameValue(seen,'a');" = false := by kernel_rfl
example : accepts "var t={x:1,y:2};with(t){for(var k in t){var gone=delete x;var gone2=delete y;}}assert.sameValue(gone,true);" = false := by kernel_rfl

example : distinct ["x","y","x"] = false := by kernel_rfl
example : distinct ["y","x"] = true := by kernel_rfl
example : coherent [⟨"p",num 1⟩,⟨"p",num 2⟩] = false := by kernel_rfl
example : coherent [⟨"p",num 1⟩,⟨"p",num 1⟩] = true := by kernel_rfl

end Tests
end JsProof.Test262.WithScopeTail
