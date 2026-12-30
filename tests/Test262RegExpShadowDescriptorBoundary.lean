import Test262RegExpShadowDescriptor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpShadowDescriptor.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpShadowDescriptor.lexAll s | return false
  return (RegExpShadowDescriptor.parse ts).isSome

theorem excluded_invalidKey : admitted r#"const q=/./;const row=q.exec('X');verifyProperty(row,'length',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_helperShadow : admitted r#"const q=/./;const verifyProperty=q.exec('X');verifyProperty(verifyProperty,'groups',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_target : admitted r#"const q=/./;const row=q.exec('X');verifyProperty(q,'groups',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_twice : admitted r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,enumerable:true,writable:true,});other();"# = false := by kernel_rfl
theorem excluded_duplicated : admitted r#"const q=/./;const row=q.exec('X');verifyProperty(row,'groups',{configurable:true,writable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_helperInternal : admitted r#"const q=/./;const __push=q.exec('X');verifyProperty(__push,'groups',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl
theorem excluded_hasOwn : admitted r#"const q=/./;const isEnumerable=q.exec('X');verifyProperty(isEnumerable,'groups',{configurable:true,enumerable:true,writable:true,});"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_invalidKey
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_helperShadow
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_twice
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_duplicated
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_helperInternal
#print axioms JsProof.Test262.RegExpShadowDescriptor.Boundary.excluded_hasOwn

end JsProof.Test262.RegExpShadowDescriptor.Boundary
