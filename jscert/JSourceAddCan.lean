import JSourceAddSelect
import JSourcePutString

/-! CanPut after a missing own descriptor must consult the prototype
    chain and finally check extensibility on the original receiver. -/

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

/-- Facts shared by the original string receiver and ordinary objects.
No assumption is made about the own query of this receiver. The caller
must supply its actual result, including exotic behaviour. -/
structure FreshPut.Room (st : E .t_state) (l : E .t_object_loc) (o : Object)
    (c m : T) (word : Text) (i : Nat) : Prop where
  ready : HeapReplay.Ready st l o c m
  state : StateOK st.val
  methods : Property.Methods st l
  define : slot (record o c m) "object_define_own_prop_" = atom "builtin_define_own_prop_default"
  extensible : o.extensible = true
  parent : slot (getObj st.val l.val) "object_proto_" = loc i
  chain : ChainMiss st.val word (loc i)

theorem StringAdd.room (heap : StringGet.Heap st l o str) (openObj : o.extensible = true)
    (licensed : StringExotic.available word = true) :
    FreshPut.Room st l o sampleClass.val (StringReplay.methods str) word 70 :=
  ⟨heap.layout.ready,heap.state,StringPut.methods heap,rfl,openObj,heap.parent,heap.chain licensed⟩

theorem StringAdd.lookup (ready : HeapReplay.Ready st l o c m) (extensible : o.extensible = true)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_5" [l.val,getter st.val]) :
    out = F.out_ter_2 st F.true_0 := by
  cases at_spec_object_can_put_5 run code (quiet rfl) with
  | red_spec_object_can_put_5_undef _ post _ addr b ext =>
    obtain ⟨eq,reply⟩ := pair_args (unwrap r778 code).2
    have ha : addr = l := Subtype.ext eq
    have hs : post = st := Subtype.ext (UniqueGet.returned reply).1
    subst addr post
    have h : b = F.true_0 :=
      Subtype.ext ((FreshDefine.extension ready extensible ext).trans Property.on.symm)
    rw [h]
  | red_spec_object_can_put_5_accessor _ _ _ _ x =>
    exact (Forced.attr_not_missing (a:=F.attributes_accessor_of_1 x)
      (UniqueGet.returned (pair_args (unwrap r778 code).2).2).2).elim
  | red_spec_object_can_put_5_data _ _ _ _ x =>
    exact (Forced.attr_not_missing (a:=F.attributes_data_of_1 x)
      (UniqueGet.returned (pair_args (unwrap r778 code).2).2).2).elim

theorem StringAdd.inherited (heap : FreshPut.Room st l o c m word n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_4" [l.val,units word,loc n]) :
    out = F.out_ter_2 st F.true_0 := by
  cases at_spec_object_can_put_4 run code (quiet rfl) with
  | red_spec_object_can_put_4_null =>
    have bad := (triple (unwrap r777 code).2).2.2
    rw [null_value] at bad
    cases bad
  | red_spec_object_can_put_4_not_null _ _ addr k proto reply _ query next =>
    obtain ⟨ptr,name,parent⟩ := triple (unwrap r777 code).2
    have clean : proto.val.ok = true := single_arg
      (show (F.value_object_1 proto).val.ok = true by rw [parent]; simp [loc,T.ok])
    rw [Property.receiver clean] at parent
    have no := lookup_missing heap.state (heap.chain) query (by
      change op {} "spec_object_get_prop" [proto.val,k.val] = _
      rw [name,parent]
      exact node_eq r835 (both_ok (by simp [loc,T.ok]) (text_clean word)))
    apply StringAdd.lookup heap.ready heap.extensible next
    change op {} "spec_object_can_put_5" [addr.val,reply.val] = _
    rw [ptr,no]
    exact node_eq r778 (both_ok heap.ready.pointer (answer_clean heap.state))

theorem StringAdd.own_miss (heap : FreshPut.Room st l o c m word n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_2" [l.val,units word,getter st.val]) :
    out = F.out_ter_2 st F.true_0 := by
  cases Property.at_spec_object_can_put_2 run code (quiet rfl) with
  | red_spec_object_can_put_2_accessor _ _ _ _ _ x =>
    exact (Forced.attr_not_missing (a:=F.attributes_accessor_of_1 x)
      (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2).elim
  | red_spec_object_can_put_2_data _ _ _ _ _ x =>
    exact (Forced.attr_not_missing (a:=F.attributes_data_of_1 x)
      (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2).elim
  | red_spec_object_can_put_2_undef _ post _ addr k _ parent probe next =>
    obtain ⟨ptr,name,reply⟩ := triple (unwrap r776 code).2
    have hs : post = st := Subtype.ext (read_ret reply).1
    subst post
    have checked : op {} "object_proto" [st.val,addr.val,parent.val] = yes := probe
    rw [ptr] at checked
    have result := ((proto _ _ _).mp checked).2.trans heap.parent
    apply StringAdd.inherited heap next
    change op {} "spec_object_can_put_4" [addr.val,k.val,parent.val] = _
    rw [ptr,name,result]
    exact node_eq r777 (three_ok heap.ready.pointer (text_clean _)
      (by simp [loc,T.ok]))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.room
#print axioms JsProof.JSCert.Source.StringAdd.lookup
#print axioms JsProof.JSCert.Source.StringAdd.inherited
#print axioms JsProof.JSCert.Source.StringAdd.own_miss
