import JSourceAddCan

/-! Construct the permission proof and characterize the second lookup
    using the same own-lookup interface. Both stages validate that the
    name is missing on the actual prototype chain. -/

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
variable {prior : E .t_out} {item : E .t_value} {fields : E .t_descriptor}


theorem StringAdd.allow (heap : FreshPut.Room st l o c m word n)
    (name : key.val = units word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    Execution.Derives cfg (.expr st cx (F.spec_object_can_put_2_3 l key (DataGet.missing st))
      (F.out_ter_2 st F.true_0)) := by
  refine .red_spec_object_can_put_2_undef st st cx l key _ (F.value_object_1 (addressOf n))
    ?_ (.red_spec_object_can_put_4_not_null st cx l key (addressOf n) _
      _ (lookup_exists cfg cx heap.state (heap.chain) name rfl) ?_)
  · have value : (F.value_object_1 (addressOf n)).val = loc n :=
      ptr_node (x:=loc n) (by simp [loc,T.ok])
    exact (proto _ _ _).mpr ⟨three_ok heap.state.clean heap.ready.pointer
      (by rw [value];simp [loc,T.ok]),value.trans heap.parent.symm⟩
  · change Execution.Derives cfg (.expr st cx
      (F.spec_object_can_put_5_2 l (DataGet.missing st)) _)
    rw [←(DataGet.empty heap.state.clean).1]
    exact .red_spec_object_can_put_5_undef st st cx l F.true_0
      (heap.ready.extensible heap.extensible)

theorem FreshPut.can_put (heap : FreshPut.Room st l o c m word n)
    (name : key.val = units word)
    (selected : ∀ p, own p ↔ p = DataGet.missing st) :
    PutAttempt.Can cfg st cx l key own out ↔ out = F.out_ter_2 st F.true_0 := by
  constructor
  · rintro ⟨_,prior,hit,next⟩
    have get := (selected prior).mp hit
    apply StringAdd.own_miss heap next
    change op {} "spec_object_can_put_2" [l.val,key.val,prior.val] = _
    rw [name,get,(DataGet.empty heap.state.clean).2]
    exact node_eq r776 (three_ok heap.ready.pointer (text_clean _) (answer_clean heap.state))
  · rintro rfl
    exact ⟨has_method heap.state heap.ready.pointer (node_eq (xs:=[]) r328 rfl)
      (node_eq (xs:=[]) r121 rfl) heap.methods.can,
      DataGet.missing st,(selected _).mpr rfl,StringAdd.allow heap name cfg cx⟩

theorem StringAdd.can_put (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (name : key.val = units word) (licensed : StringExotic.available word = true)
    (selected : ∀ p, own p ↔ p = DataGet.missing st) :
    PutAttempt.Can cfg st cx l key own out ↔ out = F.out_ter_2 st F.true_0 :=
  FreshPut.can_put (StringAdd.room heap openObj licensed) name selected

def StringAdd.Property (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (own : Getter → Prop) (r : Getter) : Prop :=
  holds (F.object_method_4 F.object_get_prop__0 st l F.builtin_get_prop_default_0) ∧
    ∃ p, own p ∧ Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2_3 l key p) r)

theorem StringAdd.property (heap : StringGet.Heap st l o str)
    (name : key.val = units word) (licensed : StringExotic.available word = true)
    (selected : ∀ p, own p ↔ p = DataGet.missing st) :
    StringAdd.Property cfg st cx l key own r ↔ r = DataGet.missing st := by
  constructor
  · rintro ⟨_,p,hit,next⟩
    have get := (selected p).mp hit
    apply Subtype.ext
    rw [(DataGet.empty heap.state.clean).2]
    apply StringGet.continuation (d:=none) heap (fun _ => licensed) next
    change op {} "spec_object_get_prop_2" [l.val,key.val,p.val] = _
    rw [name,get,(DataGet.empty heap.state.clean).2]
    exact node_eq r837 (three_ok heap.layout.ready.pointer (text_clean _) (answer_clean heap.state))
  · rintro rfl
    exact ⟨(DataGet.string heap.layout.ready).property,DataGet.missing st,
      (selected _).mpr rfl,StringGet.missing heap name licensed cfg cx⟩

theorem StringAdd.previous_property (heap : StringGet.Heap st l o str)
    (name : key.val = units word) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) r) ↔
      StringAdd.Property cfg st cx l key (FreshDefine.original cfg st cx l key) r := by
  constructor
  · intro run
    refine ⟨(DataGet.string heap.layout.ready).property,?_⟩
    apply StringGet.before_property heap.layout.ready name run
    change op {} "spec_object_get_prop" [l.val,key.val] = _
    rw [name]
    exact node_eq r835 (both_ok heap.layout.ready.pointer (text_clean _))
  · rintro ⟨dispatch,p,query,next⟩
    exact .red_spec_object_get_prop st cx l key _ _ dispatch
      (.red_spec_object_get_prop_1_default st cx l key p r query next)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.allow
#print axioms JsProof.JSCert.Source.FreshPut.can_put
#print axioms JsProof.JSCert.Source.StringAdd.can_put
#print axioms JsProof.JSCert.Source.StringAdd.property
#print axioms JsProof.JSCert.Source.StringAdd.previous_property
