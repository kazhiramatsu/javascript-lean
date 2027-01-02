import JSourceDefineNext

/-! Decompose the full default definition call, retaining the original
    method dispatch and continuation. Only the own query is abstracted. -/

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

def FullDefine.Steps (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (entry : Descriptor) (strict : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  ∃ prior, own prior ∧
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_2_5 l key (HeapReplay.fields entry) strict prior) out)

def FullDefine.Runs (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (entry : Descriptor) (strict : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  holds (F.object_method_4 F.object_define_own_prop__0 st l F.builtin_define_own_prop_default_0) ∧
  FullDefine.Steps cfg st cx l key entry strict own out

def FreshDefine.original (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (prior : Getter) : Prop :=
  Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) prior)

theorem FullDefine.default_steps
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_1" [atom "builtin_define_own_prop_default",
      l.val,key.val,(HeapReplay.fields entry).val,strict.val]) :
    FullDefine.Steps cfg st cx l key entry strict (FreshDefine.original cfg st cx l key) out := by
  cases at_spec_object_define_own_prop_1 run code (quiet rfl) with
  | red_spec_object_define_own_prop_1_default _ _ ptr k desc fail _ reply own next =>
    have h := (unwrap r789 code).2
    simp only [List.cons.injEq] at h
    have hl : ptr = l := Subtype.ext h.2.1
    have hk : k = key := Subtype.ext h.2.2.1
    have hd : desc = HeapReplay.fields entry := Subtype.ext h.2.2.2.1
    have hf : fail = strict := Subtype.ext h.2.2.2.2.1
    subst ptr k desc fail
    exact ⟨reply,own,next⟩
  | red_spec_object_define_own_prop_array_1 =>
    have h := (List.cons.inj (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_array" : String) ≠
      "builtin_define_own_prop_default") (unwrap r124 h).1)
  | red_spec_object_define_own_prop_args_obj =>
    have h := (List.cons.inj (unwrap r789 code).2).1
    exact False.elim ((by decide : ("builtin_define_own_prop_args_obj" : String) ≠
      "builtin_define_own_prop_default") (unwrap r123 h).1)

def FullDefine.Defines (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (entry : Descriptor) (strict : E .t_bool)
    (out : E .t_out) : Prop :=
  Execution.Derives cfg (.expr st cx
    (F.spec_object_define_own_prop_4 l key (HeapReplay.fields entry) strict) out)

theorem FullDefine.dispatch (heap : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (clean : strict.val.ok = true) (keyOK : key.val.ok = true) :
    FullDefine.Defines cfg st cx l key entry strict out ↔
      FullDefine.Runs cfg st cx l key entry strict (FreshDefine.original cfg st cx l key) out := by
  constructor
  · intro run
    have code : (F.spec_object_define_own_prop_4 l key (HeapReplay.fields entry) strict).val =
        .node "spec_object_define_own_prop"
          [l.val,key.val,(HeapReplay.fields entry).val,strict.val] :=
      node_eq r788 (by simp [heap.pointer,keyOK,HeapReplay.fields,clean,T.ok])
    refine ⟨heap.method (node_eq (xs:=[]) r335 rfl) (node_eq (xs:=[]) r125 rfl) ordinary,?_⟩
    unfold FullDefine.Defines at run
    generalize he : F.spec_object_define_own_prop_4 l key (HeapReplay.fields entry) strict
      = expr at run code
    cases at_spec_object_define_own_prop run code (quiet rfl) with
    | red_spec_object_define_own_prop _ _ ptr k desc fail impl _ probe next =>
      have eq := (unwrap r788 code).2
      simp only [List.cons.injEq] at eq
      obtain ⟨locEq,keyEq,descEq,failEq,_⟩ := eq
      have hit := ((method _ _ _ _).mp probe).2
      have selector : F.object_define_own_prop__0.val = atom "object_define_own_prop_" :=
        node_eq (xs := []) r335 rfl
      rw [locEq,selector,heap.found] at hit
      apply FullDefine.default_steps next
      change op {} "spec_object_define_own_prop_1"
        [impl.val,ptr.val,k.val,desc.val,fail.val] = _
      rw [locEq,keyEq,descEq,failEq,hit.trans ordinary]
      exact node_eq r789 (by simp [atom_clean,heap.pointer,keyOK,HeapReplay.fields,clean,T.ok])
  · rintro ⟨dispatch,prior,own,next⟩
    exact Execution.Derives.red_spec_object_define_own_prop st cx l key _ strict _ _ dispatch
      (.red_spec_object_define_own_prop_1_default st cx l key _ strict _ prior own next)

def FreshDefine.Steps (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (strict : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  ∃ prior, own prior ∧
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_2_5 l key (HeapReplay.fields (.fresh v)) strict prior) out)

def FreshDefine.Runs (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (strict : E .t_bool)
    (own : Getter → Prop) (out : E .t_out) : Prop :=
  holds (F.object_method_4 F.object_define_own_prop__0 st l F.builtin_define_own_prop_default_0) ∧
  FreshDefine.Steps cfg st cx l key v strict own out

def FreshDefine.Defines (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (v : Objects.Value) (strict : E .t_bool)
    (out : E .t_out) : Prop :=
  Execution.Derives cfg (.expr st cx
    (F.spec_object_define_own_prop_4 l key (HeapReplay.fields (.fresh v)) strict) out)

theorem FreshDefine.default_steps
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_1" [atom "builtin_define_own_prop_default",
      l.val,key.val,(HeapReplay.fields (.fresh v)).val,strict.val]) :
    FreshDefine.Steps cfg st cx l key v strict (FreshDefine.original cfg st cx l key) out :=
  FullDefine.default_steps (entry:=.fresh v) run code

theorem FreshDefine.dispatch (heap : HeapReplay.Ready st l o c m)
    (ordinary : slot (record o c m) "object_define_own_prop_" =
      atom "builtin_define_own_prop_default")
    (clean : strict.val.ok = true) (keyOK : key.val.ok = true) :
    FreshDefine.Defines cfg st cx l key v strict out ↔
      FreshDefine.Runs cfg st cx l key v strict (FreshDefine.original cfg st cx l key) out :=
  FullDefine.dispatch (entry:=.fresh v) heap ordinary clean keyOK

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FullDefine.default_steps
#print axioms JsProof.JSCert.Source.FullDefine.dispatch
#print axioms JsProof.JSCert.Source.FreshDefine.default_steps
#print axioms JsProof.JSCert.Source.FreshDefine.dispatch
