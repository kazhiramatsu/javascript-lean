import JSourceRejectHit

/-! Complete definition operations, from receiver to final result,
    for a non-configurable entry. The same proof applies to the
    guarded method or to the repaired string own method. -/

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

open Typed.Invariant.Script.RejectSteps
variable {mode : Bool} {old : Descriptor}


theorem StringReject.when_present (heap : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (fixed : old.configurable = false)
    {own : Getter → Prop}
    (present : ∀ prior, own prior ↔ prior.val = answer st.val (readDescriptor (some old))) :
    FreshDefine.Runs cfg st cx l (HeapReplay.key valid) v (StringDefine.throwing mode) own out ↔
    StringReject.Outcome cfg st cx mode out := by
  constructor
  · rintro ⟨_,prior,hit,run⟩
    have eq := (present prior).mp hit
    apply StringReject.finish (c:=l.val) (m:=units word) (v:=v) fixed run
    change op {} "spec_object_define_own_prop_2"
      [l.val,units word,(HeapReplay.fields (.fresh v)).val,(StringDefine.throwing mode).val,
        prior.val] = _
    rw [StringDefine.mode_eq,eq]
    exact node_eq r790 (by simp [answer,readDescriptor,HeapReplay.fields,heap.state,heap.pointer,
      text_clean,flag,T.ok])
  · intro done
    refine ⟨heap.method (node_eq (xs:=[]) r335 rfl) (node_eq (xs:=[]) r125 rfl) ordinary,
      F.ret_2 st (F.full_descriptor_some_1 (Field.attr old)),?_,?_⟩
    · exact (present _).mpr (StringReject.reply heap.state old)
    · exact StringReject.resume fixed F.true_0 (heap.extensible openObj) done

theorem StringReject.history (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word) (fixed : old.configurable = false)
    (hit : UniqueGet.answerAt o str word = some (some old)) :
    FreshDefine.Defines cfg st cx l (HeapReplay.key valid) v (StringDefine.throwing mode) out ↔
    StringReject.Outcome cfg st cx mode out := by
  rw [FreshDefine.dispatch heap.layout.ready rfl (StringDefine.clean mode) (text_clean word)]
  exact StringReject.when_present heap.layout.ready rfl openObj valid fixed
    (fun _ => StringGet.prior_own heap valid hit)

theorem StringReject.corrected (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word) (fixed : old.configurable = false)
    (hit : StringIndex.own str o (.string word) = some old) :
    StringDefine.Run cfg st cx l (HeapReplay.key valid) v (StringDefine.throwing mode) out ↔
    StringReject.Outcome cfg st cx mode out := by
  apply StringReject.when_present heap.layout.ready rfl openObj valid fixed
  intro prior
  rw [StringOwn.iff heap.layout valid,hit]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.when_present
#print axioms JsProof.JSCert.Source.StringReject.history
#print axioms JsProof.JSCert.Source.StringReject.corrected
