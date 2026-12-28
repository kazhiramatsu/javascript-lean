import Test262RegExpShadow
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpShadow.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_reserved : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return data;}};const rx=new Custom();const out=rx.exec(\"xv\");assert.sameValue(\"Fv\",\"xv\".replace(rx,\"$<toString>\"));" = false := by kernel_rfl

theorem excluded_prototype : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return data;}};const rx=new Custom();const out=rx.exec(\"xv\");assert.sameValue(\"Fv\",\"xv\".replace(rx,\"$<__proto__>\"));" = false := by kernel_rfl

theorem excluded_member : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return data;}};const rx=new Custom();const out=rx.exec(\"xv\");assert.sameValue(undefined,out.groups.hasOwnProperty);" = false := by kernel_rfl

theorem excluded_proto_literal : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec(\"xv\");Array.prototype.groups={__proto__:\"z\"};" = false := by kernel_rfl

theorem excluded_duplicate : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;return data;}};const rx=new Custom();const out=rx.exec(\"xv\");Array.prototype.groups={q:\"z\",q:\"y\"};" = false := by kernel_rfl

theorem excluded_wrong_target : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(other.groups).bar=\"B\";return data;}};const rx=new Custom();const out=rx.exec(\"xv\");assert(out.hasOwnProperty(\"groups\"));" = false := by kernel_rfl

theorem excluded_result_alias : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return inp;}};const rx=new Custom();const out=rx.exec(\"xv\");assert(out.hasOwnProperty(\"groups\"));" = false := by kernel_rfl

theorem excluded_return_cut : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return\ndata;}};const rx=new Custom();const out=rx.exec(\"xv\");assert(out.hasOwnProperty(\"groups\"));" = false := by kernel_rfl

theorem excluded_shadow_ctor : accepted "class RegExp extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return data;}};const rx=new RegExp();const out=rx.exec(\"xv\");assert(out.hasOwnProperty(\"groups\"));" = false := by kernel_rfl

theorem excluded_wrong_source : accepted "const rx=/(?<head>z)|(?<tail>y)/;const out=other.exec(\"y\");assert(out.hasOwnProperty(\"groups\"));" = false := by kernel_rfl

theorem excluded_extra : accepted "const rx=/(?<head>z)|(?<tail>y)/;const out=rx.exec(\"y\");assert(out.hasOwnProperty(\"groups\"));assert(false);" = false := by kernel_rfl

theorem excluded_dangling : accepted "class Custom extends RegExp{exec(inp){const data=[\"x\",\"R\"];data.index=0;data.groups={foo:\"F\"};Object.getPrototypeOf(data.groups).bar=\"B\";return data;}};const rx=new Custom();const out=rx.exec(\"xv\");assert.sameValue(\"x\",\"xv\".replace(rx,\"$<x\"));" = false := by kernel_rfl

end JsProof.Test262.RegExpShadow.Boundary

#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_prototype
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_member
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_proto_literal
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_wrong_target
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_result_alias
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_return_cut
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_shadow_ctor
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_wrong_source
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpShadow.Boundary.excluded_dangling
