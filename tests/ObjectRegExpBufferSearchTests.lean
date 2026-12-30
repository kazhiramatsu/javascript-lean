import ObjectRegExpBufferCompile
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
namespace JsProof.Objects.RegExpBuffer.Tests
open Values (Text)

def codes (s : String) := (bytes s).map Char.toNat

def span (body flags : String) (subject : Text) (index : Nat := 0) :=
  match decode (codes body) (codes flags) with
  | none => none
  | some p => some ((search .ecma2025 p subject (.ofNat index)).map fun (h : RegExpCore.Hit) =>
      (h.start.index,h.stop.index))

theorem starts : span "\\Aq" "u" [10,113] = some none := by kernel_rfl
theorem multiline : span "\\Aq" "um" [10,113] = some none := by kernel_rfl
theorem nonzero : span "\\Ax" "gyv" [120,120] 1 = some none := by kernel_rfl
theorem still_behind : span "(?<=\\Aq)q" "yu" [113,113] 1 = some (some (1,2)) := by kernel_rfl
theorem embedded : span "q(?=\\z)" "u" [113,10] = some none := by kernel_rfl
theorem opposite : span "q(?!\\z)" "um" [113,10] = some (some (0,1)) := by kernel_rfl
theorem middle : span "\\r\\Z\\n" "v" [13,10] = some (some (0,2)) := by kernel_rfl
theorem behind_end : span "(?<=q\\Z)[^]" "u" [113,13,10] = some (some (1,2)) := by kernel_rfl
theorem before_end :
    span "q\\Z(?:\\r\\n|[\\n\\r\\u2028\\u2029])$" "u" [113,13,10] =
      some (some (0,3)) := by kernel_rfl
theorem second_lf : span "\\Z" "u" [10,10] = some (some (1,1)) := by kernel_rfl
theorem pair_width : span "\\A[^]\\z" "v" [0xD83D,0xDE00] = some (some (0,2)) := by kernel_rfl
theorem pair_start : span "(?<=\\A[^])\\Z" "uy" [0xD83D,0xDE00,13] 2 =
    some (some (2,2)) := by kernel_rfl
theorem no_suffix : span "\\z?" "u" [] = none := by kernel_rfl
theorem no_prefix : span "q\\Z" "m" [] = none := by kernel_rfl
theorem no_look : span "(?<=\\Az" "u" [122] = none := by kernel_rfl
theorem no_orphan : span "\\z)" "u" [] = none := by kernel_rfl

#print axioms JsProof.Objects.RegExpBuffer.Tests.starts
#print axioms JsProof.Objects.RegExpBuffer.Tests.multiline
#print axioms JsProof.Objects.RegExpBuffer.Tests.nonzero
#print axioms JsProof.Objects.RegExpBuffer.Tests.still_behind
#print axioms JsProof.Objects.RegExpBuffer.Tests.embedded
#print axioms JsProof.Objects.RegExpBuffer.Tests.opposite
#print axioms JsProof.Objects.RegExpBuffer.Tests.middle
#print axioms JsProof.Objects.RegExpBuffer.Tests.behind_end
#print axioms JsProof.Objects.RegExpBuffer.Tests.before_end
#print axioms JsProof.Objects.RegExpBuffer.Tests.second_lf
#print axioms JsProof.Objects.RegExpBuffer.Tests.pair_width
#print axioms JsProof.Objects.RegExpBuffer.Tests.pair_start
#print axioms JsProof.Objects.RegExpBuffer.Tests.no_suffix
#print axioms JsProof.Objects.RegExpBuffer.Tests.no_prefix
#print axioms JsProof.Objects.RegExpBuffer.Tests.no_look
#print axioms JsProof.Objects.RegExpBuffer.Tests.no_orphan

end JsProof.Objects.RegExpBuffer.Tests
