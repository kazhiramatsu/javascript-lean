import JSourceAddQuery

/-! The object branch creates a fully writable data descriptor. Retain
    its complete rule conclusion on both sides of the own-query repair. -/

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


def StringAdd.Commit (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (value : Objects.Value) (b : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  ∃ edit, FreshDefine.Runs cfg st cx l key value b own edit ∧
    Execution.Derives cfg (.expr st cx (F.spec_object_put_5_1 edit) out)

def StringAdd.Through (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (value : Objects.Value) (b : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  holds (F.object_method_4 F.object_put__0 st l F.builtin_put_default_0) ∧
  PutAttempt.Can cfg st cx l key own (F.out_ter_2 st F.true_0) ∧
  own (DataGet.missing st) ∧
  StringAdd.Property cfg st cx l key own (DataGet.missing st) ∧
  StringAdd.Commit cfg st cx l key value b own out

theorem StringAdd.fields (v : Objects.Value) :
    F.descriptor_intro_data_4 (StringPut.item v) F.true_0 F.true_0 F.true_0 =
      HeapReplay.fields (.fresh v) := by
  apply Subtype.ext
  change op {} "descriptor_intro_data"
    [(StringPut.item v).val,F.true_0.val,F.true_0.val,F.true_0.val] = _
  rw [StringPut.value,Property.on]
  exact compute_eq r161 (by simp [yes,flag,T.ok]) rfl

theorem StringAdd.four (ready : HeapReplay.Ready st l o c m)
    (define : slot (record o c m) "object_define_own_prop_" = atom "builtin_define_own_prop_default")
    (name : key.val = units word)
    (clean : b.val.ok = true) (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_4"
      [l.val,l.val,units word,.val v,b.val,getter st.val]) :
    StringAdd.Commit cfg st cx l key v b (FreshDefine.original cfg st cx l key) out := by
  cases at_spec_object_put_4 run code (quiet rfl) with
  | red_spec_object_put_4_accessor _ _ _ _ _ _ _ _ _ _ a =>
    exact (Forced.attr_not_missing (a:=F.attributes_accessor_of_1 a)
      (UniqueGet.returned (six (unwrap r848 code).2).2.2.2.2.2).2).elim
  | red_spec_object_put_4_not_accessor_prim _ _ _ prim =>
    exact (Property.not_primitive ready.pointer prim (six (unwrap r848 code).2).1).elim
  | red_spec_object_put_4_not_accessor_object _ post _ d _ addr k item fail _ _ edit _ _
      create write cont =>
    obtain ⟨_,ptr,keyEq,xEq,modeEq,reply⟩ := six (unwrap r848 code).2
    have same : post = st := Subtype.ext (UniqueGet.returned reply).1
    subst post
    rw [show addr = l from Subtype.ext ptr,show k = key from Subtype.ext
      (keyEq.trans name.symm),create,show item = StringPut.item v from Subtype.ext
        (xEq.trans (StringPut.value v).symm),StringAdd.fields,show fail = b from
          Subtype.ext modeEq] at write
    exact ⟨edit,(FreshDefine.dispatch ready define clean
      (by rw [name]; exact text_clean _)).mp write,cont⟩

theorem FreshPut.resume (ready : HeapReplay.Ready st l o c m) (state : StateOK st.val)
    (methods : Property.Methods st l)
    (define : slot (record o c m) "object_define_own_prop_" = atom "builtin_define_own_prop_default")
    (name : key.val = units word) (clean : b.val.ok = true)
    (top : holds (F.object_method_4 F.object_put__0 st l F.builtin_put_default_0))
    (can : PutAttempt.Can cfg st cx l key (FreshDefine.original cfg st cx l key) (F.out_ter_2 st F.true_0))
    (miss : FreshDefine.original cfg st cx l key (DataGet.missing st))
    (query : Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 l key) (DataGet.missing st)))
    (run : StringAdd.Commit cfg st cx l key v b (FreshDefine.original cfg st cx l key) out) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key (StringPut.item v) b) out) := by
  obtain ⟨edit,update,next⟩ := run
  apply (PutAttempt.dispatch state ready.pointer
    (by rw [name];exact text_clean _) methods (StringPut.clean v) clean).mpr
  refine ⟨top,_,can,.red_spec_object_put_2_true st st cx _ l key _ b _ _ miss ?_⟩
  refine .red_spec_object_put_3_not_data st st cx _ l key _ b (Field.access none none false false)
    _ out F.full_descriptor_undef_0 (.inl rfl) query ?_
  rw [←(DataGet.empty state.clean).1]
  exact .red_spec_object_put_4_not_accessor_object st st cx F.full_descriptor_undef_0 l l key
    (StringPut.item v) b (Field.data v true true true) _ edit out (.inl rfl)
    (StringAdd.fields v).symm ((FreshDefine.dispatch ready define clean
      (by rw [name]; exact text_clean _)).mpr update) next

theorem StringAdd.resume (heap : StringGet.Heap st l o str) (name : key.val = units word)
    (clean : b.val.ok = true)
    (run : StringAdd.Through cfg st cx l key v b (FreshDefine.original cfg st cx l key) out) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key (StringPut.item v) b) out) := by
  obtain ⟨top,can,miss,query,edit⟩ := run
  exact FreshPut.resume heap.layout.ready heap.state (StringPut.methods heap) rfl
    name clean top can miss
    ((StringAdd.previous_property heap name).mpr query) edit

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.fields
#print axioms JsProof.JSCert.Source.StringAdd.four
#print axioms JsProof.JSCert.Source.FreshPut.resume
#print axioms JsProof.JSCert.Source.StringAdd.resume
