import JPreservationLocalVarLaws

/-!
Declaration binding for eval code with no function declarations,
JsPrettyRules.v 2796–2834. The variable environment comes from the
context, not from a presumed lexical head. A probe of "arguments"
runs even for non-function code. Its result may be either Boolean.
-/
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

def evalCode := atom "codetype_eval"

theorem eval_clean : evalCode.ok = true := atom_clean _
theorem eval_ct : F.codetype_eval_0.val = evalCode := node_eq (xs := []) r143 rfl
theorem true_bit : F.true_0.val = yes := compute_eq (xs := []) r996 rfl rfl
theorem yes_clean : yes.ok = true := Branch.boolean_clean _
theorem not_function (h : F.codetype_func_0.val = evalCode) : False :=
  (by decide : ("codetype_func" : String) ≠ "codetype_eval") (unwrap r144 h).1
theorem differ : F.codetype_eval_0 ≠ F.codetype_func_0 := by
  intro h
  exact not_function ((congrArg Subtype.val h.symm).trans eval_ct)

structure EvalDeclarations (p : T) (xs : List T) (strict : Bool) : Prop where
  clean : p.ok = true
  strictness : op {} "prog_intro_strictness" [p] = flag strict
  functions : op {} "prog_funcdecl" [p] = nilV
  variables : op {} "prog_vardecl" [p] = ls xs

structure Plan (cfg : Input) (st : St) (cx : Ctx) (p l : T)
    (xs : List T) (strict bit : Bool) (post : St) : Prop where
  declarations : EvalDeclarations p xs strict
  head : ∃ env tail, F.execution_ctx_variable_env_1 cx = F.sym47 env tail ∧
    env.val = l ∧ tail.val.ok = true
  probe : Asked cfg st cx l (units arguments) bit
  install : Hoisted cfg st cx l xs true strict post

theorem Plan.live (a : Plan cfg st cx p l xs strict bit post) : l.ok = true :=
  a.install.state.env_clean a.install.live

theorem Plan.last (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_8" [p,yes,l]) :
    out.val = normalOut post.val emptyRV := by
  cases Script.Global.at_spec_binding_inst_8 run code (quiet rfl) with
  | red_spec_binding_inst_8 _ env _ src config _ child =>
    obtain ⟨pEq,configEq,envEq⟩ := triple (unwrap r520 code).2
    apply a.install.proof.force child
    change op {} _ [env.val,op {} "prog_vardecl" [src.val],
      config.val,op {} "prog_intro_strictness" [src.val]] = _
    rw [envEq,pEq,configEq,a.declarations.variables,a.declarations.strictness]
    exact node_eq r537 (Catch.four_ok a.live a.install.keys.clean yes_clean
      (Branch.boolean_clean _))

theorem Plan.skipArguments (a : Plan cfg st cx p l xs strict bit post)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_binding_inst_6"
      [evalCode,absent,p,nilV,nilV,yes,l,normalOut st.val (flag bit)]) :
    out.val = normalOut post.val emptyRV := by
  have ready : Normal st.val (flag bit) := .value (.primitive (.boolean bit))
  cases Script.Global.at_spec_binding_inst_6 run code (quiet_normal rfl a.install.state ready) with
  | red_spec_binding_inst_6_arguments =>
    exact False.elim (not_function (eight (unwrap r518 code).2).1)
  | red_spec_binding_inst_6_no_arguments env _ after _ _ _ src _ _ config _ _ _ child =>
    obtain ⟨_,_,pEq,_,_,configEq,envEq,receipt⟩ := eight (unwrap r518 code).2
    have same : after = st := Subtype.ext (Branch.read_bool (b := bit) receipt).1
    subst after
    apply a.last child
    change op {} _ [src.val,config.val,env.val] = _
    rw [pEq,configEq,envEq]
    exact node_eq r520 (three_ok a.declarations.clean yes_clean a.live)

end JsProof.JSCert.Typed.Invariant.Local
