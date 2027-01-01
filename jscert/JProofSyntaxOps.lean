import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5
import JValid
import JSyntaxProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Values Objects
theorem dropFast (s : String) : (s.drop 13).toString = String.ofList (s.toList.drop 13) := by
  change (s.drop 13).copy = _
  rw [← String.toList_copy_drop, String.ofList_toList]
theorem total_add_infos_prog_2 (x0 : E .t_bool) (x1 : E .t_prog) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.add_infos_prog_2 x0 x1) := by
  apply safe
  apply calcOp (k:="add_infos_prog") (xs:=[x0.val, x1.val]) r81 (by simp [h0, h1])
  exact annotateOk x0.val [] x1.val h0 rfl h1
theorem total_convert_literal_to_prim_1 (x0 : E .t_literal) (h0 : x0.val.ok = true) (payload : ¬ (x0.val.tag == "literal_null") = true → 0 < x0.val.args.length) : Safe (@F.convert_literal_to_prim_1 x0) := by
  apply safe
  apply calcOp (k:="convert_literal_to_prim") (xs:=[x0.val]) r150 (by simp [h0])
  change (if x0.val.tag == "literal_null" then nullV else asVal (x0.val.atN 0)).ok = true
  split
  · simp [nullV,T.ok]
  · rename_i h; exact goodAs (okAt h0 (payload h))
theorem total_execution_ctx_initial_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.execution_ctx_initial_1 x0) := by
  apply safe
  apply calcOp (k:="execution_ctx_initial") (xs:=[x0.val]) r186 (by simp [h0])
  change (ctx rootLex rootLex (pre "prealloc_global") x0.val).ok = true
  have g := preOk "prealloc_global" (by decide +kernel)
  simp [ctx,rootLex,ls,globalEnv,T.ok,g,h0]
theorem total_funcbody_empty_1 (x0 : E .t_funcbody) (h0 : x0.val.ok = true) : Safe (@F.funcbody_empty_1 x0) := by
  apply safe
  apply calcOp (k:="funcbody_empty") (xs:=[x0.val]) r289 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_funcbody_is_strict_1 (x0 : E .t_funcbody) (h0 : x0.val.ok = true) (nested : 0 < (x0.val.atN 0).args.length) (len0 : 0 < x0.val.args.length) : Safe (@F.funcbody_is_strict_1 x0) := by
  apply safe
  apply calcOp (k:="funcbody_is_strict") (xs:=[x0.val]) r291 (by simp [h0])
  exact okAt (okAt h0 len0) nested
theorem total_funcbody_prog_1 (x0 : E .t_funcbody) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.funcbody_prog_1 x0) := by
  apply safe
  apply calcOp (k:="funcbody_prog") (xs:=[x0.val]) r292 (by simp [h0])
  exact (okAt h0 len0)
theorem total_funcdecl_body_1 (x0 : E .t_funcdecl) (h0 : x0.val.ok = true) (len0 : 2 < x0.val.args.length) : Safe (@F.funcdecl_body_1 x0) := by
  apply safe
  apply calcOp (k:="funcdecl_body") (xs:=[x0.val]) r293 (by simp [h0])
  exact (okAt h0 len0)
theorem total_funcdecl_name_1 (x0 : E .t_funcdecl) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.funcdecl_name_1 x0) := by
  apply safe
  apply calcOp (k:="funcdecl_name") (xs:=[x0.val]) r294 (by simp [h0])
  exact (okAt h0 len0)
theorem total_funcdecl_parameters_1 (x0 : E .t_funcdecl) (h0 : x0.val.ok = true) (len0 : 1 < x0.val.args.length) : Safe (@F.funcdecl_parameters_1 x0) := by
  apply safe
  apply calcOp (k:="funcdecl_parameters") (xs:=[x0.val]) r295 (by simp [h0])
  exact (okAt h0 len0)
theorem total_is_syntactic_eval_1 (x0 : E .t_expr) (h0 : x0.val.ok = true) : Safe (@F.is_syntactic_eval_1 x0) := by
  apply safe
  apply calcOp (k:="is_syntactic_eval") (xs:=[x0.val]) r301 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_parse_3 (x0 : E .t_string) (x1 : E .t_bool) (x2 : E .t_prog) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.parse_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="parse") (xs:=[x0.val, x1.val, x2.val]) r381 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_prog_funcdecl_1 (x0 : E .t_prog) (h0 : x0.val.ok = true) (len : 1 < x0.val.args.length) : Safe (@F.prog_funcdecl_1 x0) := by
  apply safe
  apply calcOp (k:="prog_funcdecl") (xs:=[x0.val]) r444 (by simp [h0])
  exact funcsOK h0 len
theorem total_prog_intro_strictness_1 (x0 : E .t_prog) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.prog_intro_strictness_1 x0) := by
  apply safe
  apply calcOp (k:="prog_intro_strictness") (xs:=[x0.val]) r446 (by simp [h0])
  exact (okAt h0 len0)
theorem total_prog_vardecl_1 (x0 : E .t_prog) (h0 : x0.val.ok = true) (shape : VarShape x0.val) : Safe (@F.prog_vardecl_1 x0) := by
  apply safe
  apply calcOp (k:="prog_vardecl") (xs:=[x0.val]) r447 (by simp [h0])
  change (ls (collectVars x0.val)).ok = true
  simp only [ls,T.ok]; exact varsOK _ h0 shape
theorem total_state_initial_0 : Safe (@F.state_initial_0) := by
  apply safe
  apply calcOp (k:="state_initial") (xs:=[]) r983 (rfl)
  exact initial_ok
theorem total_string_of_propname_1 (x0 : E .t_propname) (h0 : x0.val.ok = true) (d : Datum) (prop : x0.val.atN 0 = .val (.primitive d)) : Safe (@F.string_of_propname_1 x0) := by
  apply safe
  apply calcOp (k:="string_of_propname") (xs:=[x0.val]) r988 (by simp [h0])
  have he : syntaxOps {} "string_of_propname" [x0.val] = some (toStr d) := by
    change (match x0.val.atN 0 with | .val (.primitive a) => some (toStr a) | _ => none) = _
    rw [prop]
  have h1 : numeric "string_of_propname" [x0.val] = none := by rfl
  have h2 : descriptors "string_of_propname" [x0.val] = none := by rfl
  have h3 : heapOps "string_of_propname" [x0.val] = none := by rfl
  have h4 : refs "string_of_propname" [x0.val] = none := by rfl
  have h5 : control "string_of_propname" [x0.val] = none := by rfl
  have h6 : operators "string_of_propname" [x0.val] = none := by rfl
  unfold compute
  rw [h1,h2,h3,h4,h5,h6,he]
  exact goodString d
theorem total_prealloc_native_error_1 (x0 : E .t_native_error) (h0 : x0.val.ok = true) (key : String) (e : x0.val = atom key) (native : key ∈ ["native_error_eval","native_error_ref","native_error_range","native_error_syntax","native_error_type","native_error_uri"]) : Safe (@F.prealloc_native_error_1 x0) := by
  apply safe
  apply calcOp (k:="prealloc_native_error") (xs:=[x0.val]) r405 (by simp [h0])
  rw [e]
  apply preOk ("prealloc_" ++ key)
  simp at native
  rcases native with h|h|h|h|h|h <;> subst key <;> decide +kernel
theorem total_prealloc_native_error_proto_1 (x0 : E .t_native_error) (h0 : x0.val.ok = true) (key : String) (e : x0.val = atom key) (native : key ∈ ["native_error_eval","native_error_ref","native_error_range","native_error_syntax","native_error_type","native_error_uri"]) : Safe (@F.prealloc_native_error_proto_1 x0) := by
  apply safe
  apply calcOp (k:="prealloc_native_error_proto") (xs:=[x0.val]) r406 (by simp [h0])
  rw [e]
  apply preOk ("prealloc_native_error_proto_" ++ (key.drop 13).toString)
  rw [dropFast]
  simp at native
  rcases native with h|h|h|h|h|h <;> subst key <;> decide +kernel
end JsProof.JSCert.Typed.Total
