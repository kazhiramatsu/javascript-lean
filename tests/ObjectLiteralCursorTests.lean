import ObjectLiteralCursorReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace JsProof.Objects.LiteralCursor.Tests
open Values (Text)

def assess (s q template : Text) (n : Nat) :=
  let h := heap n [] 37
  let mode := RegExpReplace.render (route q) RegExpReplace.unboxed 0
  (RegExpReplace.run (api q) mode h (.object 0) (.primitive (.text s))
    (.primitive (.text template))).map fun t =>
      (t.1,t.2.node 0,t.2.nodes.length-h.nodes.length,t.2.extra)

def returned (s : Text) (hits : Nat) :=
  some (Completion.normal (Value.primitive (.text s)),some (slot (some 1) 0),hits,37)

theorem stale_index : assess [3] [3] [4] 32 = returned [4] 1 := by kernel_rfl

theorem global : assess [3,5,3] [3] [4] 1 = returned [4,5,4] 2 := by kernel_rfl

theorem initial_miss : assess [7] [3] [4] 99 = returned [7] 0 := by kernel_rfl

theorem advance_empty : assess [3] [] [4] 1 = returned [4,3,4] 2 := by kernel_rfl

theorem final_empty : assess [] [] [3] 4 = returned [3] 1 := by kernel_rfl

theorem stale_reset : assess [7] [3] [4] 99 ≠
    some (.normal (.primitive (.text [7])),some (slot (some 1) 99),0,37) := by
  rw [initial_miss]
  decide

theorem short_budget :
    RegExpReplace.scan (route []) (request [3]) 2 (heap 0 [] 37) = none := by kernel_rfl

theorem wrong_receiver :
    invoke [3] (heap 0 [] 37) (.object 2) .undef [.primitive (.text [3])] = none := by kernel_rfl

theorem forged_exec :
    invoke [3] (heap 0 [] 37) (.object 13) (.object 0) [.primitive (.text [3])] = none := by kernel_rfl

theorem missing_brand :
    invoke [3] (heap 0 [] 37) (.object 2) (.object 1) [.primitive (.text [3])] =
      some (.typeError,heap 0 [] 37) := by kernel_rfl

#print axioms JsProof.Objects.LiteralCursor.Tests.stale_index
#print axioms JsProof.Objects.LiteralCursor.Tests.global
#print axioms JsProof.Objects.LiteralCursor.Tests.initial_miss
#print axioms JsProof.Objects.LiteralCursor.Tests.advance_empty
#print axioms JsProof.Objects.LiteralCursor.Tests.final_empty
#print axioms JsProof.Objects.LiteralCursor.Tests.stale_reset
#print axioms JsProof.Objects.LiteralCursor.Tests.short_budget
#print axioms JsProof.Objects.LiteralCursor.Tests.wrong_receiver
#print axioms JsProof.Objects.LiteralCursor.Tests.forged_exec
#print axioms JsProof.Objects.LiteralCursor.Tests.missing_brand

end JsProof.Objects.LiteralCursor.Tests
