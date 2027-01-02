import FlowClassStringPatternPairStart
import FlowClassStringPatternBorrowHome
import Test262StringReplacePlain

/-! The complete allocation equations uniquely determine the two closure
    layouts. In particular neither operation can alter a boxed receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

theorem allocated_iff {h name i t} : Allocated h name i t ↔ allocate h name = (i,t) := by
  refine ⟨And.left,?_⟩
  intro eq
  have real := allocated h name
  rw [eq] at real
  exact real

theorem preserves {h name i t} (ok : Allocated h name i t) :
    t.extra = h.extra ∧ ∀ j o, h.node j = some o → t.node j = some o := by
  have eq : t = (allocate h name).2 := (congrArg Prod.snd ok.1).symm
  rw [eq]
  exact ⟨rfl,fun _ _ read => Heap.allocate_preserves (Heap.allocate_preserves read _) _⟩

theorem immediate_iff {h d v t} : Immediate h d v t ↔ immediate h d = (v,t) := by
  refine ⟨And.left,?_⟩
  intro eq
  have real := returned h d
  rw [eq] at real
  exact real

theorem returned_preserves {h d v t} (ok : Immediate h d v t) :
    t.extra = h.extra ∧ ∀ j o, h.node j = some o → t.node j = some o := by
  have eq : t = (immediate h d).2 := (congrArg Prod.snd ok.1).symm
  rw [eq]
  exact ⟨rfl,fun _ _ read => Heap.allocate_preserves read _⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
