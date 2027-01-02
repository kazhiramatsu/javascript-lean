import JSourceSetterSelect

/-! The successful permission check still performs the second own
    lookup. Its descriptor also selects the non-data path on replay. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.AddSteps
variable {g setter parent : Option Nat} {en co : Bool}
  {expr : E .t_ext_expr} {b : E .t_bool} {n : Nat} {d : Option Descriptor}
  {k : E .t_string} {p : Getter}

theorem Setter.two
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (ok : StateOK st.val) (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) (flag_ok : b.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_2"
      [l.val,l.val,key.val,x.val,b.val,normalOut st.val yes]) :
    Setter.Invoke cfg st cx i l x out := by
  cases Property.at_spec_object_put_2 run code
    (quiet_normal rfl ok (Property.on_normal _)) with
  | red_spec_object_put_2_false _ t =>
    exact (Property.off_rejected (st:=t) (six (unwrap r846 code).2).2.2.2.2.2).elim
  | red_spec_object_put_2_true _ t _ recv addr k item bit _ prior read next =>
    obtain ⟨recvEq,ptr,keyEq,xEq,modeEq,reply⟩ := six (unwrap r846 code).2
    have same : t = st := Subtype.ext (Property.on_read (st:=t) (a:=F.true_0) reply)
    have hl : addr = l := Subtype.ext ptr
    have hk : k = key := Subtype.ext keyEq
    subst t addr k
    obtain ⟨d,parent,head,own⟩ := Setter.local_shape path
    have hit := (Setter.own head valid name).mp read
    apply Setter.three path ok valid name value flag_ok own next
    change op {} "spec_object_put_3" [recv.val,l.val,key.val,item.val,bit.val,prior.val] = _
    rw [recvEq,xEq,modeEq,hit,Inherited.represents ok.clean]
    refine node_eq r847 (Property.six_ok path.valid.2 path.valid.2
      (by rw [name];exact text_clean _) value flag_ok ?_)
    cases d with
    | none => exact answer_clean ok
    | some desc => exact Property.result_ok ok desc

theorem Setter.record (g : Option Nat) (i : Nat) (en co : Bool) :
    F.attributes_accessor_of_1 (Field.access g (some i) en co) =
      HeapReplay.attribute (.accessor g (some i) en co) :=
  Subtype.ext (Field.attr_val (.accessor g (some i) en co))

theorem Setter.replay
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (valid : Text.Valid word) (name : key.val = units word)
    (run : Setter.Invoke cfg st cx i l x out) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_2_6
      (F.value_object_1 l) l key x b (F.out_ter_2 st F.true_0)) out) := by
  obtain ⟨reply,call,rest⟩ := run
  have last : Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4_6 (F.value_object_1 l) l key x b
        (Inherited.reply st (some (.accessor g (some i) en co)))) out) := by
    rw [← Accessor.dret path.valid.1]
    exact .red_spec_object_put_4_accessor st st cx _ _ _ l key x b _ reply out
      (Setter.present g i en co).symm (Setter.distinct i) rfl call rest
  have query := (path.produce valid name cfg cx).execution
  obtain ⟨d,parent,head,own⟩ := Setter.local_shape path
  refine .red_spec_object_put_2_true st st cx _ l key x b out _
    (head.local_read valid name cfg cx).execution ?_
  rcases own with rfl | rfl
  · exact .red_spec_object_put_3_not_data st st cx _ l key x b
      (Field.access g (some i) en co) _ out _ (.inl rfl) query last
  · exact .red_spec_object_put_3_not_data st st cx _ l key x b
      (Field.access g (some i) en co) _ out _
      (.inr (congrArg F.full_descriptor_some_1 (Setter.record g i en co).symm)) query last

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.two
#print axioms JsProof.JSCert.Source.Setter.record
#print axioms JsProof.JSCert.Source.Setter.replay
