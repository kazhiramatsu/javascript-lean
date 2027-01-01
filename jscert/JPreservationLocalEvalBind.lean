import JPreservationLocalEvalProbe

namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post next : St} {xs : List T} {bit : Bool}
  {env : E .t_env_loc}
open Script.Global (nil_eq six variables_empty false_bit bit_out)

open Script.Global (arguments spelling atom_clean text_clean functions_empty seven eight)
variable {p : T} {program : E .t_prog} {tail : E (.seq .t_env_loc)}

def evalBinding (program : E .t_prog) :=
  F.spec_binding_inst_4 F.codetype_eval_0 F.None_0 program F.nil_0

def binding (p : T) := T.node "spec_binding_inst" [evalCode,absent,p,nilV]

theorem binding_eq (clean : program.val.ok = true) :
    (evalBinding program).val = binding program.val := by
  change op {} "spec_binding_inst" [F.codetype_eval_0.val,(@F.None_0 .t_object_loc).val,
    program.val,(@F.nil_0 .t_value).val] = _
  rw [eval_ct,Catch.none_eq,nil_eq]
  exact node_eq r512 (Catch.four_ok eval_clean Catch.none_ok clean Catch.nil_ok)

theorem Plan.notCall (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_1" [evalCode,absent,p,nilV,l]) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_1 run code (quiet rfl) with
  | red_spec_binding_inst_1_function =>
    exact False.elim (not_function (Catch.quint (unwrap r513 code).2).1)
  | red_spec_binding_inst_1_not_function env _ _ ct src actuals _ _ child =>
    obtain ⟨ctEq,_,pEq,supplied,envEq⟩ := Catch.quint (unwrap r513 code).2
    apply a.functions child
    change op {} _ [ct.val,(@F.None_0 .t_object_loc).val,
      src.val,(@F.nil_0 .t_string).val,actuals.val,env.val] = _
    rw [ctEq,Catch.none_eq,pEq,nil_eq,supplied,envEq]
    apply node_eq r515
    simp [eval_clean,Catch.none_ok,a.declarations.clean,Catch.nil_ok,a.live]

theorem Plan.chosen (a : Plan cfg st cx p l xs strict bit post)
    (split : F.execution_ctx_variable_env_1 cx = F.sym47 env tail) : env.val = l := by
  obtain ⟨x,rest,pick,envEq,clean⟩ := a.head
  have eq : (F.execution_ctx_variable_env_1 cx).val = ls (l :: rest.val.args) := by
    rw [pick]
    change op {} _ [x.val,rest.val] = _
    rw [envEq]
    exact compute_eq r47 (both_ok a.live clean) rfl
  exact (cons_view (a := env.val) (tail := tail.val)
    ((congrArg Subtype.val split.symm).trans eq) rfl).1

theorem Plan.force (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = binding p) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst run code (quiet rfl) with
  | red_spec_binding_inst env rest _ _ ct fn src actuals _ split child =>
    obtain ⟨ctEq,fnEq,pEq,supplied⟩ := Catch.quad (unwrap r512 code).2
    apply a.notCall child
    change op {} _ [ct.val,fn.val,src.val,actuals.val,env.val] = _
    rw [ctEq,fnEq,pEq,supplied,a.chosen split]
    exact node_eq r513 (Catch.five_ok eval_clean Catch.none_ok a.declarations.clean
      Catch.nil_ok a.live)

end JsProof.JSCert.Typed.Invariant.Local
