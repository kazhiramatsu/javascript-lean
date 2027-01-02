import JSourceDefineCommit

/-! Before the final write, recover the exact heap from the missing
    descriptor reply and show that the extensibility guard has one value. -/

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

theorem FreshDefine.extension (heap : HeapReplay.Ready st l o c m)
    (openObj : o.extensible = true) {answer : E .t_bool}
    (h : holds (F.object_extensible_3 st l answer)) : answer.val = yes := by
  have step : compute {} "object_extensible" [st.val,l.val,answer.val] =
      some (flag (slot (getObj st.val l.val) "object_extensible_" == answer.val)) := by rfl
  change op {} "object_extensible" [st.val,l.val,answer.val] = yes at h
  rw [HeapReplay.holds_iff r337 step,heap.found,T.beq_iff] at h
  exact h.2.symm.trans (congrArg flag openObj)

theorem FullDefine.commit_of_missing (heap : HeapReplay.Ready st l o c m)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_2"
      [l.val,units word,(HeapReplay.fields entry).val,t,getter st.val]) :
    out = F.out_ter_2 (heap.put valid entry) F.true_0 := by
  cases at_spec_object_define_own_prop_2 run code (quiet rfl) with
  | red_spec_object_define_own_prop_2 _ post _ ptr k desc strict prev ext _ check next =>
    have h := (unwrap r790 code).2
    simp only [List.cons.injEq] at h
    have hl : ptr = l := Subtype.ext h.1
    have ret := read_ret (x:=post.val) (y:=prev.val) h.2.2.2.2.1
    have hs : post = st := Subtype.ext ret.1
    subst ptr post
    apply FullDefine.commit (entry:=entry) (t:=strict.val) heap valid next
    change op {} "spec_object_define_own_prop_3"
      [l.val,k.val,desc.val,strict.val,prev.val,ext.val] = _
    rw [h.2.1,h.2.2.1,ret.2,FreshDefine.extension heap openObj check]
    have clean := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at clean
    apply node_eq r791
    change [l.val,units word,T.fields _,strict.val,missing,yes].all T.ok = true
    simp [heap.pointer,text_clean,clean.2.2.2.1,missing_clean,yes,flag,T.ok]

def FullDefine.next (l : E .t_object_loc) (key : E .t_string)
    (entry : Descriptor) (strict : E .t_bool) (st : E .t_state) :=
  F.spec_object_define_own_prop_2_5 l key (HeapReplay.fields entry)
    strict (F.ret_2 st F.full_descriptor_undef_0)

theorem FullDefine.missing_iff (heap : HeapReplay.Ready st l o c m)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (FullDefine.next l (HeapReplay.key valid) entry strict st) out) ↔
    out = F.out_ter_2 (heap.put valid entry) F.true_0 := by
  constructor
  · intro run
    apply FullDefine.commit_of_missing (t:=strict.val) heap openObj valid run
    have reply : op {} "ret" [st.val,F.full_descriptor_undef_0.val] = getter st.val := by
      rw [missing_node]
      exact compute_eq r486 (both_ok heap.state missing_clean) rfl
    change op {} "spec_object_define_own_prop_2"
      [l.val,units word,_,strict.val,op {} "ret" [st.val,F.full_descriptor_undef_0.val]] = _
    rw [reply]
    apply node_eq r790
    have ready : (getter st.val).ok = true := by simp [getter,answer,T.ok,heap.state,missing_clean]
    simp [HeapReplay.fields,heap.pointer,text_clean,clean,ready,T.ok]
  · rintro rfl
    exact Execution.Derives.red_spec_object_define_own_prop_2 st st cx l (HeapReplay.key valid)
      (HeapReplay.fields entry) strict F.full_descriptor_undef_0 F.true_0 _
      (heap.extensible openObj)
      (.red_spec_object_define_own_prop_3_undef_true st cx l _ _ _ _ _
        (FullDefine.choose_full entry) ((heap.set_iff valid entry _).mpr rfl))

def FreshDefine.next (l : E .t_object_loc) (key : E .t_string)
    (v : Objects.Value) (strict : E .t_bool) (st : E .t_state) :=
  F.spec_object_define_own_prop_2_5 l key (HeapReplay.fields (.fresh v))
    strict (F.ret_2 st F.full_descriptor_undef_0)

theorem FreshDefine.commit_of_missing (heap : HeapReplay.Ready st l o c m)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_2"
      [l.val,units word,(HeapReplay.fields (.fresh v)).val,t,getter st.val]) :
    out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 :=
  FullDefine.commit_of_missing (entry:=.fresh v) heap openObj valid run code

theorem FreshDefine.missing_iff (heap : HeapReplay.Ready st l o c m)
    (openObj : o.extensible = true) (valid : Text.Valid word)
    (clean : strict.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (FreshDefine.next l (HeapReplay.key valid) v strict st) out) ↔
    out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 :=
  FullDefine.missing_iff (entry:=.fresh v) heap openObj valid clean

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FreshDefine.extension
#print axioms JsProof.JSCert.Source.FullDefine.commit_of_missing
#print axioms JsProof.JSCert.Source.FullDefine.missing_iff
#print axioms JsProof.JSCert.Source.FreshDefine.commit_of_missing
#print axioms JsProof.JSCert.Source.FreshDefine.missing_iff
