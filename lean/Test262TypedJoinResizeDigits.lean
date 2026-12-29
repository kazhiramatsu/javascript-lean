import Test262NumberText
import Test262Reflexivity

/-!
Cache three checked binary64 spellings separately. Reusing these proofs
avoids expanding NumberText.render for every byte of every join trace.
No shortcut for arbitrary digits is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedJoinResize.Control
open Values

theorem seven : NumberText.render (.ofNat 7) = some [55] := by kernel_rfl
theorem eight : NumberText.render (.ofNat 8) = some [56] := by kernel_rfl
theorem nine : NumberText.render (.ofNat 9) = some [57] := by kernel_rfl

end JsProof.Test262.TypedJoinResize.Control
