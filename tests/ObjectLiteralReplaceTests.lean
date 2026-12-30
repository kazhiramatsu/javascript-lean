import ObjectLiteralReplaceLimit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000

namespace JsProof.Objects.LiteralReplace.Tests
open Strings.Replacement (applyText positions)
open Values (Text Number)

theorem overlapping : positions .all [120,120,120] [120,120] = [0] := by kernel_rfl

theorem trailing_empty : (trace [97,98] []).map (·.start.index) = [0,1,2] := by kernel_rfl

theorem pair_interior :
    applyText .all [0xd804,0xdc39] [] [45] = [45,0xd804,45,0xdc39,45] := by kernel_rfl

theorem non_ascii :
    (code [0x3bb]).seek [0x3a9,0x3bb,0x3bb] (.ofNat 0) =
      some (entry [0x3a9,0x3bb,0x3bb] [0x3bb] 1) := by kernel_rfl

theorem final_skip : (code []).seek [90,90] (.ofNat 3) = none := by kernel_rfl

theorem read_zero :
    (RegExpCore.array 0 [51,56] 0 (entry [51,56] [56] 1)).own RegExpExec.zeroKey =
      some (.fresh (.primitive (.text [56]))) := by kernel_rfl

theorem missing_ref :
    applyText .all [97] [97] [36,49,48,36,60,88,62] =
      [36,49,48,36,60,88,62] := by kernel_rfl

theorem dollar_groups :
    applyText .all [97,98,99] [98] [36,96,36,38,36,39,36,36] =
      [97,97,98,99,36,99] := by kernel_rfl

theorem cap : (code []).start (.ofNat (2^53)) = 9007199254740991 := clamped []

theorem fixed {s : Text} (full : s.length = 9007199254740991) (xs : List RegExpCore.Hit) :
    ¬ Visits s [] 0 xs := (separates full).2 xs

#print axioms JsProof.Objects.LiteralReplace.Tests.overlapping
#print axioms JsProof.Objects.LiteralReplace.Tests.trailing_empty
#print axioms JsProof.Objects.LiteralReplace.Tests.pair_interior
#print axioms JsProof.Objects.LiteralReplace.Tests.non_ascii
#print axioms JsProof.Objects.LiteralReplace.Tests.final_skip
#print axioms JsProof.Objects.LiteralReplace.Tests.read_zero
#print axioms JsProof.Objects.LiteralReplace.Tests.missing_ref
#print axioms JsProof.Objects.LiteralReplace.Tests.dollar_groups
#print axioms JsProof.Objects.LiteralReplace.Tests.cap
#print axioms JsProof.Objects.LiteralReplace.Tests.fixed

end JsProof.Objects.LiteralReplace.Tests
