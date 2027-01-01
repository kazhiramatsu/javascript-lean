import JSourceDefineBridge

/-! Isolate every missing-descriptor request affected by the signed
    index conversion. Ordinary fields, dispatch and the continuation are
    identical on the two sides. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open Typed.Invariant.Script.DefineSteps

variable {expr : E .t_ext_expr} {strict : E .t_bool}


theorem StringDefine.history (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) (old : UniqueGet.answerAt o str word = some none) :
    FreshDefine.Defines cfg st cx l (HeapReplay.key valid) v strict out ↔
      out = F.out_ter_2 (heap.layout.ready.put valid (.fresh v)) F.true_0 := by
  rw [FreshDefine.dispatch heap.layout.ready rfl clean (text_clean word)]
  apply FreshDefine.when_absent heap.layout.ready rfl openObj valid clean
  intro prior
  rw [FreshDefine.original,StringGet.prior_own heap valid old,←(DataGet.empty heap.state.clean).2]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem StringDefine.stuck (heap : StringGet.Heap st l o str)
    (miss : o.own (.string Restore.decimalUnits) = none) (clean : strict.val.ok = true) :
    ¬ FreshDefine.Defines cfg st cx l (HeapReplay.key (NumberInput.valid 2147483648))
      v strict out := by
  rw [FreshDefine.dispatch heap.layout.ready rfl clean (text_clean _)]
  rintro ⟨_,prior,own,_⟩
  obtain ⟨_,seen,_⟩ := UniqueGet.forced heap.layout (NumberInput.valid 2147483648) own
    (node_eq r832 (both_ok heap.layout.ready.pointer (text_clean _)))
  change UniqueGet.answerAt o str Restore.decimalUnits = _ at seen
  rw [UniqueGet.answerAt,miss] at seen
  cases ((IndexReport.excluded str _).mpr rfl).symm.trans seen

theorem StringDefine.original_answer
    (absent : StringIndex.own str o (.string word) = none) (other : word ≠ Restore.decimalUnits) :
    UniqueGet.answerAt o str word = some none := by
  rw [StringIndex.own] at absent
  rw [UniqueGet.answerAt]
  cases hit : o.own (.string word) with
  | some desc => rw [hit] at absent; cases absent
  | none =>
    rw [hit] at absent
    change StringIndex.property str (.string word) = none at absent
    have safe := mt (IndexReport.excluded str word).mp other
    change IndexReport.answer str word = _
    rw [IndexReport.answer] at safe ⊢
    rw [absent] at safe ⊢
    split
    · rfl
    split
    · rename_i same negative
      rw [ite_eq_right same,ite_eq_left negative] at safe
      exact (safe rfl).elim
    · rfl

theorem StringDefine.unchanged (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word) (clean : strict.val.ok = true)
    (absent : StringIndex.own str o (.string word) = none) :
    FreshDefine.Defines cfg st cx l (HeapReplay.key valid) v strict out ↔
      word ≠ Restore.decimalUnits ∧ StringDefine.Run cfg st cx l (HeapReplay.key valid) v strict out := by
  by_cases safe : word = Restore.decimalUnits
  · subst word
    have miss : o.own (.string Restore.decimalUnits) = none := by
      rw [StringIndex.own] at absent
      cases h : o.own (.string Restore.decimalUnits) with
      | none => rfl
      | some => rw [h] at absent; cases absent
    exact ⟨fun h => (StringDefine.stuck heap miss clean h).elim,fun h => (h.1 rfl).elim⟩
  · rw [StringDefine.history heap openObj valid clean (StringDefine.original_answer absent safe),
      StringDefine.run_iff heap openObj valid clean absent,and_iff_right safe]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.history
#print axioms JsProof.JSCert.Source.StringDefine.stuck
#print axioms JsProof.JSCert.Source.StringDefine.original_answer
#print axioms JsProof.JSCert.Source.StringDefine.unchanged
