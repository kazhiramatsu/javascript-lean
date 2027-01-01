import JSourceAddRun

/-! Reconstruct the complete earlier Put when the old spelling
    conversion also misses. Isolate the key at which it gets stuck. -/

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

open Typed.Invariant.Script.AddSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}

open JsProof.Test262
variable {prior : E .t_out} {item : E .t_value}


variable {x : Datum} {i : Nat}

theorem StringAdd.original (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (licensed : StringExotic.available word = true)
    (old : UniqueGet.answerAt o str word = some none) :
    StringPut.Original cfg st cx l (HeapReplay.key valid) (.primitive x) mode out ↔
      out = F.out_void_1 (heap.layout.ready.put valid (.fresh (.primitive x))) := by
  have selected : ∀ p, FreshDefine.original cfg st cx l (HeapReplay.key valid) p ↔
      p = DataGet.missing st := by
    intro p
    rw [FreshDefine.original,StringGet.prior_own heap valid old,
      ←(DataGet.empty heap.state.clean).2]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  exact (StringAdd.raw_iff heap openObj rfl licensed (StringDefine.clean mode) selected).trans
    (StringAdd.result heap openObj valid licensed (StringDefine.clean mode) selected)

theorem StringAdd.agreement (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (licensed : StringExotic.available word = true)
    (absent : StringIndex.own str o (.string word) = none) :
    StringPut.Original cfg st cx l (HeapReplay.key valid) (.primitive x) mode out ↔
      word ≠ Restore.decimalUnits ∧ StringAdd.Run cfg st cx l (HeapReplay.key valid) x mode out := by
  by_cases edge : word = Restore.decimalUnits
  · subst word
    have miss : o.own (.string Restore.decimalUnits) = none := by
      rw [StringIndex.own] at absent
      cases h : o.own (.string Restore.decimalUnits) with
      | none => rfl
      | some => rw [h] at absent; cases absent
    exact ⟨fun h => (StringPut.stuck heap miss h).elim,fun h => (h.1 rfl).elim⟩
  · rw [StringAdd.original heap openObj valid licensed (StringDefine.original_answer absent edge),
      StringAdd.run_iff heap openObj valid licensed,and_iff_right edge,and_iff_right absent]

theorem StringAdd.decimal (i : Nat) : StringExotic.available (ByteIndex.digits i) = true := by
  have names : ∀ c : Fin 58, DescriptorScripts.reserved c.val = [] := by decide +kernel
  apply StringDefine.available
  cases cut : ByteIndex.digits i with
  | nil => rfl
  | cons c cs =>
    have hit : c ∈ ByteIndex.digits i := cut.symm ▸ List.mem_cons_self
    have bounds := NumberInput.digit hit
    have eq : DescriptorScripts.reserved c = [] := names ⟨c,by omega⟩
    rw [DescriptorScripts.freshField,eq]
    rfl

theorem StringAdd.post_changed (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word) (absent : o.own (.string word) = none) :
    heap.layout.ready.put valid (.fresh (.primitive x)) ≠ st := by
  intro same
  have newer := (heap.layout.ready.afterPut valid (.fresh (.primitive x))).found
  rw [same,heap.layout.ready.found] at newer
  have stored := congrArg (fun t => t.atN 0) newer
  have obj : o = o.put (.string word) (.fresh (.primitive x)) := T.obj.inj stored
  have copy := congrArg (fun y : Object => y.own (.string word)) obj
  change o.own (.string word) = (o.put _ _).own (.string word) at copy
  rw [absent,Object.own_put] at copy
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.original
#print axioms JsProof.JSCert.Source.StringAdd.agreement
#print axioms JsProof.JSCert.Source.StringAdd.decimal
#print axioms JsProof.JSCert.Source.StringAdd.post_changed
