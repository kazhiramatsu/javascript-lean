import JSourceCoercionRun
import JEraseExtra

/-! The corrected raw rule computes a complete descriptor. Reintroduce
its missing witness from the configuration flag, with no descriptor or
descriptor-sort premise from the caller. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

def Binder.image (cfg : Input) (b : B (model cfg) "bool") :=
  op cfg "descriptor_of_attributes" [op cfg "attributes_data_of"
    [op cfg "attributes_data_intro" [op cfg "value_prim" [op cfg "undef" []],
      op cfg "true" [],op cfg "true" [],b.val]]]

theorem Binder.image_def (cfg : Input) (b : B (model cfg) "bool") :
    Binder.image cfg b = op cfg "descriptor_of_attributes"
      [op cfg "attributes_data_of" [Binder.oldData cfg b]] := by
  have val : op cfg "undef" [] = Concrete.undef := by
    rw [routedCompute cfg [] r1012 rfl]; rfl
  have prim : op cfg "value_prim" [Concrete.undef] = Concrete.undef := by
    rw [routedCompute cfg [Concrete.undef] r1016 (by simp [undef,T.ok])]; rfl
  rw [Binder.image,Binder.oldData,val,prim]

theorem Binder.image_value (cfg : Input) (b : B (model cfg) "bool") :
    Binder.image cfg b = (Binder.replacement (T.same b.val yes)).val := by
  rw [Binder.image_def,Binder.old_data_value]
  let a : T := .attr (.data .undef true true (T.same b.val yes))
  have clean : a.ok = true := by simp [a,T.ok]
  have raw : op cfg "attributes_data_of" [a] = a := by
    rw [routedCompute cfg [a] r100 (by simp [clean])]
    rfl
  rw [raw,routedCompute cfg [a] r166 (by simp [clean])]
  rfl

theorem Binder.admissible (cfg : Input) (b : B (model cfg) "bool") :
    sortOK "descriptor" (Binder.image cfg b) = true := by
  rw [Binder.image_def]
  exact Binder.corrected_sort cfg b

theorem Binder.supplement (cfg : Input) (s0 s : B (model cfg) "state")
    (cx : B (model cfg) "execution_ctx") (fd : B (model cfg) "funcdecl")
    (fds : B (model cfg) "list funcdecl") (strict : B (model cfg) "strictness_flag")
    (fn : B (model cfg) "object_loc") (b : B (model cfg) "bool")
    (a : B (model cfg) "attributes") (o1 o : B (model cfg) "out")
    (guard : op cfg "attributes_configurable" [a.val] = op cfg "true" []) :
    Supplement (model cfg)
      (.expr s0.val cx.val (op cfg "spec_binding_inst_function_decls_3"
        [fd.val,fds.val,strict.val,fn.val,b.val,
         op cfg "ret" [s.val,op cfg "full_descriptor_some" [a.val]]]) o.val)
      [.expr s.val cx.val (op cfg "spec_object_define_own_prop"
         [op cfg "prealloc_global" [],op cfg "funcdecl_name" [fd.val],
          Binder.image cfg b,op cfg "true" []]) o1.val,
       .expr s.val cx.val (op cfg "spec_binding_inst_function_decls_4"
         [op cfg "env_loc_global_env_record" [],fd.val,fds.val,strict.val,fn.val,b.val,o1.val]) o.val] :=
  Supplement.red_spec_binding_inst_function_decls_3_true s0 s cx fd fds strict fn b a
    ⟨Binder.image cfg b,Binder.admissible cfg b⟩ o1 o guard rfl


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Binder.image_def
#print axioms JsProof.JSCert.Source.Binder.image_value
#print axioms JsProof.JSCert.Source.Binder.admissible
#print axioms JsProof.JSCert.Source.Binder.supplement
