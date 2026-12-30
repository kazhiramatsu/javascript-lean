import Test262RegExpBufferMethods
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpBufferCall.Tests
open Values (Text)

def codes (s : String) := (bytes s).map Char.toNat

def call (body flags : String) (s : Text) (n : Nat) (e : Observation) : Option Nat := do
  verify (← recognize (codes body) (codes flags)) s n e

theorem visible : call "\\Aq" "vg" [113,113] 0 (.found true) = some 1 := by kernel_rfl
theorem reset : call "\\Aq" "vy" [113] 1 (.found false) = some 0 := by kernel_rfl
theorem borrowed : call "q\\z" "v" [113] 1 (.first [113]) = some 1 := by kernel_rfl
theorem empty : call "q(?=\\Z)" "uv" [113] 0 (.found true) = none := by kernel_rfl
theorem end_pos : call "\\Z" "u" [13,10] 0 (.atIndex 0) = some 0 := by kernel_rfl
theorem no_middle : call "\\Z" "u" [13,10] 0 (.atIndex 1) = none := by kernel_rfl
theorem backwards : call "(?<=\\Aq)q" "vy" [113,113] 1 (.first [113]) = some 2 := by kernel_rfl
theorem stale : call "\\A" "uy" [97] 2 (.atIndex 0) = none := by kernel_rfl
theorem astral : call "[^]\\z" "ug" [0xD83D,0xDE00] 0 (.found true) = some 2 := by kernel_rfl
theorem surrogate : call "[^]\\z" "v" [0xD800] 0 (.first [0xD800]) = some 0 := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferCall.Tests.visible
#print axioms JsProof.Test262.RegExpBufferCall.Tests.reset
#print axioms JsProof.Test262.RegExpBufferCall.Tests.borrowed
#print axioms JsProof.Test262.RegExpBufferCall.Tests.empty
#print axioms JsProof.Test262.RegExpBufferCall.Tests.end_pos
#print axioms JsProof.Test262.RegExpBufferCall.Tests.no_middle
#print axioms JsProof.Test262.RegExpBufferCall.Tests.backwards
#print axioms JsProof.Test262.RegExpBufferCall.Tests.stale
#print axioms JsProof.Test262.RegExpBufferCall.Tests.astral
#print axioms JsProof.Test262.RegExpBufferCall.Tests.surrogate

end JsProof.Test262.RegExpBufferCall.Tests
