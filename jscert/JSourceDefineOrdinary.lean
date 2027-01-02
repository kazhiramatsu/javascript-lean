import JSourceDefineDispatch
import JPreservationGlobalWitness

/-! Ordinary extensible receivers. A missing own entry makes both
    strictness modes return true and commit the same full descriptor. -/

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
variable {entry : Descriptor}

theorem FullDefine.when_absent (heap : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (openObj : o.extensible = true) (valid : Text.Valid word) (clean : strict.val.ok = true)
    {own : Getter → Prop}
    (vacant : ∀ prior, own prior ↔ prior = DataGet.missing st) :
    FullDefine.Runs cfg st cx l (HeapReplay.key valid) entry strict own out ↔
      out = F.out_ter_2 (heap.put valid entry) F.true_0 := by
  constructor
  · rintro ⟨_,prior,checked,step⟩
    rw [(vacant prior).mp checked] at step
    exact (FullDefine.missing_iff heap openObj valid clean).mp step
  · intro h
    exact ⟨heap.method (node_eq (xs:=[]) r335 rfl) (node_eq (xs:=[]) r125 rfl) ordinary,
      DataGet.missing st,(vacant _).mpr rfl,(FullDefine.missing_iff heap openObj valid clean).mpr h⟩

theorem FreshDefine.ordinary_query (state : StateOK st.val) (here : Vacant st.val l.val word)
    (keyEq : key.val = units word) :
    FreshDefine.original cfg st cx l key r ↔ r = DataGet.missing st := by
  constructor
  · intro run
    have reply := own_missing state here run (by
      change op {} "spec_object_get_own_prop" [l.val,key.val] = _
      rw [keyEq]
      exact node_eq r832 (both_ok here.valid (text_clean _)))
    exact Subtype.ext (reply.trans (DataGet.empty state.clean).2.symm)
  · rintro rfl
    exact own_exists cfg cx state here keyEq

theorem FullDefine.ordinary (heap : HeapReplay.Ready st l o c m)
    (state : StateOK st.val) (here : Vacant st.val l.val word)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) (keyEq : key.val = units word) :
    FullDefine.Defines cfg st cx l key entry strict out ↔
      out = F.out_ter_2 (heap.put valid entry) F.true_0 := by
  have same : key = HeapReplay.key valid := Subtype.ext keyEq
  subst key
  rw [FullDefine.dispatch heap ordinary clean (text_clean word)]
  exact FullDefine.when_absent heap ordinary openObj valid clean
    (fun _ => FreshDefine.ordinary_query state here rfl)

theorem FreshDefine.when_absent (heap : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (openObj : o.extensible = true) (valid : Text.Valid word) (clean : strict.val.ok = true)
    {own : Getter → Prop}
    (vacant : ∀ prior, own prior ↔ prior = DataGet.missing st) :
    FreshDefine.Runs cfg st cx l (HeapReplay.key valid) v strict own out ↔
      out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 :=
  FullDefine.when_absent (entry:=.fresh v) heap ordinary openObj valid clean vacant

theorem FreshDefine.ordinary (heap : HeapReplay.Ready st l o c m)
    (state : StateOK st.val) (here : Vacant st.val l.val word)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) (keyEq : key.val = units word) :
    FreshDefine.Defines cfg st cx l key v strict out ↔
      out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 :=
  FullDefine.ordinary (entry:=.fresh v) heap state here ordinary openObj valid clean keyEq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FullDefine.when_absent
#print axioms JsProof.JSCert.Source.FreshDefine.ordinary_query
#print axioms JsProof.JSCert.Source.FullDefine.ordinary
#print axioms JsProof.JSCert.Source.FreshDefine.when_absent
#print axioms JsProof.JSCert.Source.FreshDefine.ordinary
