import JSourceCoercion
import JTIntro

/-! Witness movement on the two unmodified JTyped constructors.
The declarations record the input, both child judgments in their original
order, and the result. The leaf has only its location equality. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

structure Binder.Decl where
  start : E .t_state
  current : E .t_state
  ctx : E .t_execution_ctx
  fd : E .t_funcdecl
  remaining : E (.seq .t_funcdecl)
  strict : E .t_bool
  fn : E .t_object_loc
  configurable : E .t_bool
  existing : E .t_attributes
  intermediate : E .t_out
  result : E .t_out

def Binder.Decl.guard (p : Binder.Decl) := F.attributes_configurable_1 p.existing = F.true_0

def Binder.Decl.head (p : Binder.Decl) : Judgment :=
  .expr p.start p.ctx (F.spec_binding_inst_function_decls_3_6 p.fd p.remaining p.strict p.fn
    p.configurable (F.ret_2 p.current (F.full_descriptor_some_1 p.existing))) p.result

def Binder.Decl.define (p : Binder.Decl) (d : E .t_descriptor) : Judgment :=
  .expr p.current p.ctx (F.spec_object_define_own_prop_4 F.prealloc_global_0
    (F.funcdecl_name_1 p.fd) d F.true_0) p.intermediate

def Binder.Decl.continueWith (p : Binder.Decl) : Judgment :=
  .expr p.current p.ctx (F.spec_binding_inst_function_decls_4_7 F.env_loc_global_env_record_0
    p.fd p.remaining p.strict p.fn p.configurable p.intermediate) p.result

def Binder.Decl.children (p : Binder.Decl) (d : E .t_descriptor) :=
  [p.define d, p.continueWith]

def Binder.Decl.original (p : Binder.Decl) (children : List Judgment) : Prop :=
  p.guard ∧ ∃ Anew : E .t_attributes_data,
    Anew = Binder.fresh p.configurable ∧ children = p.children (Binder.packA Anew)

def Binder.Decl.moved (p : Binder.Decl) (children : List Judgment) : Prop :=
  p.guard ∧ ∃ d : E .t_descriptor,
    d = F.attributes_data_intro_4 F.undef_0 F.true_0 F.true_0 p.configurable ∧
    children = p.children d

theorem Binder.Anew_iff (p : Binder.Decl) (children : List Judgment) :
    p.moved children ↔ p.original children := by
  unfold Binder.Decl.moved Binder.Decl.original
  exact and_congr_right fun _ =>
    Binder.recover_Anew p.configurable (fun d => children = p.children d)

theorem Binder.original_Anew (cfg : Input) (p : Binder.Decl) (Anew : E .t_attributes_data)
    (guard : p.guard) (eq : Anew = Binder.fresh p.configurable) :
    Typed.Family19 cfg p.head (p.children (Binder.packA Anew)) :=
  Typed.Family19.red_spec_binding_inst_function_decls_3_true p.start p.current
    p.ctx p.fd p.remaining p.strict p.fn p.configurable p.existing Anew
    p.intermediate p.result guard (congrArg Binder.packA eq)

theorem Binder.packed_Anew (cfg : Input) {p : Binder.Decl} {children : List Judgment}
    (h : p.moved children) : Typed.Family19 cfg p.head children := by
  obtain ⟨guard,Anew,eq,rfl⟩ := (Binder.Anew_iff p children).mp h
  exact Binder.original_Anew cfg p Anew guard eq

theorem Binder.declares {cfg : Input} {p : Binder.Decl} {children : List Judgment}
    (h : p.original children)
    (premises : ∀ child ∈ children, Typed.Derives cfg child) : Typed.Derives cfg p.head :=
  .infer (.useFamily19 (Binder.packed_Anew cfg ((Binder.Anew_iff _ _).mpr h))) premises

def Binder.instanceGoal (st : E .t_state) (cx : E .t_execution_ctx)
    (lo : E .t_object_loc) (v : E .t_value) : Judgment :=
  .expr st cx (F.spec_function_has_instance_3_2 lo v) (F.out_ter_2 st F.true_0)

theorem Binder.lv_iff (st : E .t_state) (cx : E .t_execution_ctx)
    (lo : E .t_object_loc) (goal : Judgment) :
    (∃ v : E .t_value, v = lo ∧ goal = Binder.instanceGoal st cx lo v) ↔
    (∃ lv : E .t_object_loc, lv = lo ∧
      goal = Binder.instanceGoal st cx lo (Binder.packL lv)) :=
  Binder.recover_lv lo (fun v => goal = Binder.instanceGoal st cx lo v)

theorem Binder.original_lv (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (lo lv : E .t_object_loc) (eq : lv = lo) :
    Typed.Family28 cfg (Binder.instanceGoal st cx lo (Binder.packL lv)) [] :=
  Typed.Family28.red_spec_function_has_instance_3_eq st cx lo lv (congrArg Binder.packL eq)

theorem Binder.packed_lv (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (lo : E .t_object_loc) (v : E .t_value) (eq : v = lo) :
    Typed.Family28 cfg (Binder.instanceGoal st cx lo v) [] := by
  obtain ⟨raw,h,rfl⟩ := (Binder.move_lv lo v).mp eq
  exact Binder.original_lv cfg st cx lo raw h

theorem Binder.instance_true (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (lo : E .t_object_loc) :
    Typed.Derives cfg (Binder.instanceGoal st cx lo (Binder.packL lo)) :=
  Typed.leaf (.useFamily28 (Binder.original_lv cfg st cx lo lo rfl))


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Binder.Anew_iff
#print axioms JsProof.JSCert.Source.Binder.original_Anew
#print axioms JsProof.JSCert.Source.Binder.packed_Anew
#print axioms JsProof.JSCert.Source.Binder.declares
#print axioms JsProof.JSCert.Source.Binder.lv_iff
#print axioms JsProof.JSCert.Source.Binder.original_lv
#print axioms JsProof.JSCert.Source.Binder.packed_lv
#print axioms JsProof.JSCert.Source.Binder.instance_true
