import JSourceAddCommit

/-! An own miss eliminates the data alternatives. A matching miss
    through both prototypes eliminates the accessor call. Recover
    the precise state, receiver, name, value and throwing flag. -/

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


theorem StringAdd.three (heap : FreshPut.Room st l o c m word n)
    (name : key.val = units word)
    (clean : b.val.ok = true)
    (lookup : ∀ p, Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) p) ↔
      p = DataGet.missing st)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_3"
      [l.val,l.val,units word,.val v,b.val,getter st.val]) :
    StringAdd.Commit cfg st cx l key v b (FreshDefine.original cfg st cx l key) out := by
  cases Property.at_spec_object_put_3 run code (quiet rfl) with
  | red_spec_object_put_3_data_object _ _ _ _ _ _ _ _ x =>
    exact (Forced.attr_not_missing (a:=F.attributes_data_of_1 x)
      (UniqueGet.returned (six (unwrap r847 code).2).2.2.2.2.2).2).elim
  | red_spec_object_put_3_data_prim _ _ _ prim =>
    exact (Property.not_primitive heap.ready.pointer prim (six (unwrap r847 code).2).1).elim
  | red_spec_object_put_3_not_data _ post _ recv addr k item bit _ prior _ _ _ query next =>
    obtain ⟨recvEq,ptr,keyEq,xEq,modeEq,reply⟩ := six (unwrap r847 code).2
    have same : post = st := Subtype.ext (read_ret reply).1
    have hl : addr = l := Subtype.ext ptr
    have hk : k = key := Subtype.ext (keyEq.trans name.symm)
    subst post addr k
    have hit := (lookup _).mp query
    apply StringAdd.four heap.ready heap.define name clean next
    change op {} "spec_object_put_4" [recv.val,l.val,key.val,item.val,bit.val,prior.val] = _
    rw [recvEq,name,xEq,modeEq,hit,(DataGet.empty heap.state.clean).2]
    exact node_eq r848 (Property.six_ok heap.ready.pointer heap.ready.pointer
      (text_clean _) (by simp [T.ok]) clean (answer_clean heap.state))

theorem StringAdd.two (heap : FreshPut.Room st l o c m word n)
    (name : key.val = units word)
    (clean : b.val.ok = true)
    (lookup : ∀ p, Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) p) ↔
      p = DataGet.missing st)
    (selected : ∀ p, FreshDefine.original cfg st cx l key p ↔ p = DataGet.missing st)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_2"
      [l.val,l.val,units word,.val v,b.val,normalOut st.val yes]) :
    StringAdd.Commit cfg st cx l key v b (FreshDefine.original cfg st cx l key) out := by
  cases Property.at_spec_object_put_2 run code
    (quiet_normal rfl heap.state (Property.on_normal _)) with
  | red_spec_object_put_2_false _ post =>
    exact (Property.off_rejected (st:=post) (six (unwrap r846 code).2).2.2.2.2.2).elim
  | red_spec_object_put_2_true _ post _ recv addr k item bit _ prior read next =>
    obtain ⟨recvEq,ptr,keyEq,xEq,modeEq,reply⟩ := six (unwrap r846 code).2
    have same : post = st := Subtype.ext (Property.on_read (st:=post) (a:=F.true_0) reply)
    have hl : addr = l := Subtype.ext ptr
    have hk : k = key := Subtype.ext (keyEq.trans name.symm)
    subst post addr k
    have hit := (selected prior).mp read
    apply StringAdd.three heap name clean lookup next
    change op {} "spec_object_put_3" [recv.val,l.val,key.val,item.val,bit.val,prior.val] = _
    rw [recvEq,name,xEq,modeEq,hit,(DataGet.empty heap.state.clean).2]
    exact node_eq r847 (Property.six_ok heap.ready.pointer heap.ready.pointer
      (text_clean _) (by simp [T.ok]) clean (answer_clean heap.state))

theorem FreshPut.raw_iff (heap : FreshPut.Room st l o c m word n)
    (name : key.val = units word)
    (clean : b.val.ok = true)
    (lookup : ∀ p, Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) p) ↔
      p = DataGet.missing st)
    (selected : ∀ p, FreshDefine.original cfg st cx l key p ↔ p = DataGet.missing st) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key (StringPut.item v) b) out) ↔
      StringAdd.Commit cfg st cx l key v b (FreshDefine.original cfg st cx l key) out := by
  refine ⟨?_,FreshPut.resume heap.ready heap.state heap.methods heap.define name clean
    (has_method heap.state heap.ready.pointer (node_eq (xs:=[]) r359 rfl)
      (node_eq (xs:=[]) r138 rfl) heap.methods.put)
    ((FreshPut.can_put heap name selected).mpr rfl) ((selected _).mpr rfl) ((lookup _).mpr rfl)⟩
  intro run
  obtain ⟨_,prior,permitted,next⟩ := (PutAttempt.dispatch heap.state
    heap.ready.pointer (by rw [name];exact text_clean _) heap.methods
      (StringPut.clean v) clean).mp run
  have can := (FreshPut.can_put heap name selected).mp permitted
  subst prior
  apply StringAdd.two heap name clean lookup selected next
  change op {} "spec_object_put_2" [(F.value_object_1 l).val,l.val,key.val,
    (StringPut.item v).val,b.val,(F.out_ter_2 st F.true_0).val] = _
  rw [Property.receiver heap.ready.pointer,name,StringPut.value,
    FreshDefine.success heap.state.clean]
  exact node_eq r846 (Property.six_ok heap.ready.pointer heap.ready.pointer
    (text_clean _) (by simp [T.ok]) clean (Property.on_clean heap.state))


theorem StringAdd.raw_iff (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (name : key.val = units word) (licensed : StringExotic.available word = true)
    (clean : b.val.ok = true)
    (selected : ∀ p, FreshDefine.original cfg st cx l key p ↔ p = DataGet.missing st) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key (StringPut.item v) b) out) ↔
      StringAdd.Through cfg st cx l key v b (FreshDefine.original cfg st cx l key) out := by
  refine ⟨?_,StringAdd.resume heap name clean⟩
  intro run
  have lookup := fun p => (StringAdd.previous_property (r:=p) heap name).trans
    (StringAdd.property heap name licensed selected)
  have room := StringAdd.room heap openObj licensed
  exact ⟨has_method heap.state heap.layout.ready.pointer (node_eq (xs:=[]) r359 rfl)
      (node_eq (xs:=[]) r138 rfl) room.methods.put,
    (FreshPut.can_put room name selected).mpr rfl,(selected _).mpr rfl,
    (StringAdd.property heap name licensed selected).mpr rfl,
    (FreshPut.raw_iff room name clean lookup selected).mp run⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.three
#print axioms JsProof.JSCert.Source.StringAdd.two
#print axioms JsProof.JSCert.Source.FreshPut.raw_iff
#print axioms JsProof.JSCert.Source.StringAdd.raw_iff
