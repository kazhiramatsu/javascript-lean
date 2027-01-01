import JPreservationPropertyBranch

/-! Lift a determined value-only edit through [[Put]] in both strict
and non-strict modes. No assumption that the caller knows the final
completion, or that an arbitrary derivation is already well-formed. -/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}


structure Methods (st : St) (addr : E .t_object_loc) : Prop where
  can : slot (getObj st.val addr.val) "object_can_put_" = atom "builtin_can_put_default"
  put : slot (getObj st.val addr.val) "object_put_" = atom "builtin_put_default"

theorem Update.issue (step : Update cfg st cx addr key val b post)
    (p : Present st addr key (.data base true enum conf))
    (slots : Methods st addr) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 addr key val b)
      (F.out_void_1 post)) := by
  apply Execution.Derives.red_spec_object_put st cx addr key val b F.builtin_put_default_0
  · exact has_method p.state p.pointer (node_eq (xs := []) r359 rfl)
      (node_eq (xs := []) r138 rfl) slots.put
  refine .red_spec_object_put_1_default st cx (F.value_object_1 addr) addr key val b
    (F.out_ter_2 st F.true_0) _ ?_ ?_
  · exact ((p.can_put slots.can).iff (node_eq r774 (both_ok p.pointer p.name))).mpr
      (bit_out (b := true) p.state on)
  refine .red_spec_object_put_2_true st st cx _ _ _ _ _ _ _ p.reply ?_
  rw [← DataGet.dret p.state.clean]
  refine .red_spec_object_put_3_data_object st st cx addr addr key val b
    (Field.data base true enum conf) (patch val) _ _ rfl step.witness ?_
  exact .red_spec_object_put_5_return st post cx (F.resvalue_value_1
    (F.value_prim_1 (F.prim_bool_1 F.true_0)))

theorem Update.default_put (step : Update cfg st cx addr key val b post)
    (p : Present st addr key (.data base true enum conf))
    (slots : Methods st addr)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_object_put_1" [atom "builtin_put_default",
      addr.val,addr.val,key.val,val.val,b.val]) :
    out.val = normalOut post.val emptyRV := by
  cases at_spec_object_put_1 run code (quiet rfl) with
  | red_spec_object_put_1_default _ _ recv ptr name item bit prior _ get cont =>
    obtain ⟨_,eqRecv,eqPtr,eqName,eqVal,eqBit⟩ := six (unwrap r845 code).2
    have hit := (p.can_put slots.can).force get (by
      change op {} "spec_object_can_put" [ptr.val,name.val] = _
      rw [eqPtr,eqName]
      exact node_eq r774 (both_ok p.pointer p.name))
    apply step.permitted p cont
    change op {} "spec_object_put_2" [recv.val,ptr.val,name.val,item.val,bit.val,prior.val] = _
    rw [eqRecv,eqPtr,eqName,eqVal,eqBit,hit]
    exact node_eq r846 (six_ok p.pointer p.pointer p.name step.item_ok step.mode_ok (on_clean p.state))

theorem Update.put (step : Update cfg st cx addr key val b post)
    (p : Present st addr key (.data base true enum conf))
    (slots : Methods st addr) :
    Response cfg st cx (.node "spec_object_put" [addr.val,key.val,val.val,b.val])
      (normalOut post.val emptyRV) := by
  constructor
  · exact ⟨_,_,node_eq r844 (Catch.four_ok p.pointer p.name step.item_ok step.mode_ok),
      Script.Global.void_result step.state,step.issue p slots⟩
  · intro term o run code
    cases at_spec_object_put run code (quiet rfl) with
    | red_spec_object_put _ _ ptr name item bit methodId _ test child =>
      obtain ⟨eqPtr,eqName,eqVal,eqBit⟩ := Catch.quad (unwrap r844 code).2
      have guard : op {} "object_method"
          [F.object_put__0.val,st.val,ptr.val,methodId.val] = yes := test
      have tag : F.object_put__0.val = atom "object_put_" := node_eq (xs := []) r359 rfl
      rw [eqPtr,tag] at guard
      have picked := ((method _ _ _ _).mp guard).2.trans slots.put
      apply step.default_put p slots child
      change op {} _ [methodId.val,(F.value_object_1 ptr).val,ptr.val,name.val,item.val,bit.val] = _
      rw [show ptr = addr from Subtype.ext eqPtr,receiver p.pointer,picked,eqName,eqVal,eqBit]
      exact node_eq r845 (six_ok (atom_clean _) p.pointer p.pointer p.name step.item_ok step.mode_ok)

end JsProof.JSCert.Typed.Invariant.Property
