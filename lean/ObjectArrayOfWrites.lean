import ObjectArrayOfLaws
import ObjectArrayDescriptor
import ObjectArrayIndex

/-!
An array CreateDataPropertyOrThrow bypasses any inherited setter.
The projected fast path validates the full descriptor, updates length
if necessary, and changes neither other objects nor the extra state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration.ArrayOf
open Values

open Assign (lengthKey indexKey)

variable {S : Type} {h t : Heap S} {i k : Nat} {v : Value}

theorem installed (ok : ArrayFrom.arrayDefine h i k v = some (.normal (),t)) :
    t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
    ∃ old after n, h.node i = some old ∧ t.node i = some after ∧
      Arrays.lengthOf old = some (n,true) ∧ old.own (indexKey k) = none ∧
      Arrays.Element old n true (indexKey k) (.full (.fresh v)) after ∧
      after.own (indexKey k) = some (.fresh v) ∧
      Arrays.lengthOf after = some (max n (k+1),true) ∧
      ∀ q, q ≠ indexKey k → q ≠ lengthKey → after.own q = old.own q := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,size,rest⟩ := Assign.bind_some_iff.mp rest
  cases w with
  | false => cases rest
  | true =>
    obtain ⟨_,admit,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨after,slot,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have g : (o.extensible && (o.own (indexKey k)).isNone && decide (k < Arrays.maxLength)) = true := by
      unfold guard at admit
      split at admit
      next ok => exact ok
      · cases admit
    obtain ⟨⟨open',absent⟩,small⟩ := (show (o.extensible = true ∧
      (o.own (indexKey k)).isNone = true) ∧ k < Arrays.maxLength from by
        rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g;exact g)
    have missing := Option.isNone_iff_eq_none.mp absent
    refine ⟨rfl,fun _ ne => h.node_setNode_other ne _,o,after,n,node,
      Heap.node_setNode node _,size,missing,?_,Arrays.defined_slot slot,
      Arrays.defined_length slot (Arrays.indexKey_parses small) size,
      fun _ diff skip => Arrays.defined_frame slot diff skip⟩
    refine ⟨.fresh v,Properties.validate_iff.mp ?_,Arrays.define_slot_iff.mp slot⟩
    rw [open',missing]
    rfl

theorem ordinary_frame (ok : ArrayFrom.ordinaryDefine h i k v = some (.normal (),t)) :
    t.extra = h.extra ∧ (∀ j, j ≠ i → t.node j = h.node j) ∧
      ∃ old after, h.node i = some old ∧ t.node i = some after ∧
        Properties.Applied old (indexKey k) (.full (.fresh v)) after := by
  obtain ⟨o,node,_⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨after,done,eq,hit⟩ := ArrayFrom.installed node ok
  cases eq
  exact ⟨rfl,fun _ ne => h.node_setNode_other ne _,o,after,node,hit,done⟩

end JsProof.Objects.Iteration.ArrayOf
