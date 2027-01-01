import JSourceDefineOrdinary
import JSourceFieldsRun

/-! A writable new field on a String box. First check that both the
    string own query and the parent traversal return no descriptor.
    Then run the ordinary definition with the corrected own child.
    The result includes both the exact Boolean and the entire heap. -/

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

variable {post : E .t_state}

theorem FreshDefine.success (state : st.val.ok = true) :
    (F.out_ter_2 st F.true_0).val = normalOut st.val yes :=
  Field.bool_out st state F.true_0 true (compute_eq (xs:=[]) r996 rfl rfl)

theorem FreshDefine.post_unique (state : st.val.ok = true)
    (h : F.out_ter_2 post F.true_0 = F.out_ter_2 st F.true_0) : post = st := by
  have same := (congrArg Subtype.val h).trans (FreshDefine.success state)
  exact Subtype.ext (read_normal (x:=(F.resvalue_value_1 (F.value_prim_1
    (F.prim_bool_1 F.true_0))).val) (t:=post.val) same).1

theorem StringDefine.query_iff (heap : StringGet.Heap st l o str)
    (valid : Text.Valid word)
    (absent : StringIndex.own str o (.string word) = none) :
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) r ↔ r = DataGet.missing st := by
  rw [StringOwn.iff heap.layout valid,absent,←(DataGet.empty heap.layout.ready.state).2]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

def StringDefine.Run (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (strict : E .t_bool)
    (out : E .t_out) : Prop :=
  FreshDefine.Runs cfg st cx l key v strict (StringOwn.Derives cfg st cx l key) out

theorem StringDefine.run_iff (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) (absent : StringIndex.own str o (.string word) = none) :
    StringDefine.Run cfg st cx l (HeapReplay.key valid) v strict out ↔
      out = F.out_ter_2 (heap.layout.ready.put valid (.fresh v)) F.true_0 :=
  FreshDefine.when_absent heap.layout.ready rfl openObj valid clean
    (fun _ => StringDefine.query_iff heap valid absent)

def StringDefine.Fresh (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (strict : E .t_bool)
    (post : E .t_state) : Prop :=
  StringOwn.Derives cfg st cx l key (DataGet.missing st) ∧
  Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2_3 l key (DataGet.missing st))
    (DataGet.missing st)) ∧
  StringDefine.Run cfg st cx l key v strict (F.out_ter_2 post F.true_0)

theorem StringDefine.fresh_iff (heap : StringGet.Heap st l o str)
    (openObj : o.extensible = true) (valid : Text.Valid word) (clean : strict.val.ok = true)
    (licensed : JsProof.Test262.StringExotic.available word = true) :
    StringDefine.Fresh cfg st cx l (HeapReplay.key valid) v strict post ↔
      StringIndex.own str o (.string word) = none ∧ post = heap.layout.ready.put valid (.fresh v) := by
  constructor
  · rintro ⟨own,_,step⟩
    have absent := (StringOwn.total heap.layout valid cfg cx none).mp
      ⟨_,own,(DataGet.empty heap.layout.ready.state).2⟩
    exact ⟨absent,FreshDefine.post_unique (heap.layout.ready.afterPut valid (.fresh v)).state
      ((StringDefine.run_iff heap openObj valid clean absent).mp step)⟩
  · rintro ⟨absent,rfl⟩
    exact ⟨(StringDefine.query_iff heap valid absent).mpr rfl,
      StringGet.missing heap rfl licensed cfg cx,
      (StringDefine.run_iff heap openObj valid clean absent).mpr rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FreshDefine.success
#print axioms JsProof.JSCert.Source.FreshDefine.post_unique
#print axioms JsProof.JSCert.Source.StringDefine.query_iff
#print axioms JsProof.JSCert.Source.StringDefine.run_iff
#print axioms JsProof.JSCert.Source.StringDefine.fresh_iff
