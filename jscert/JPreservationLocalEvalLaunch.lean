import JPreservationLocalEvalBind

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

theorem Plan.run (a : Plan cfg st cx program.val l xs strict bit post) :
    Execution.Derives cfg (.expr st cx (evalBinding program) (F.out_void_1 post)) := by
  obtain ⟨env,tail,pick,envEq,_⟩ := a.head
  have functions : F.nil_0 = F.prog_funcdecl_1 program :=
    Subtype.ext (nil_eq.trans a.declarations.functions.symm)
  have variables : F.prog_vardecl_1 program = a.install.names :=
    Subtype.ext a.declarations.variables
  have strictEq : F.prog_intro_strictness_1 program = Branch.bit strict :=
    Subtype.ext a.declarations.strictness
  have args : Execution.Derives cfg (.expr st cx
      (F.spec_env_record_has_binding_2 env F.lit19) (F.out_ter_2 st (Branch.bit bit))) := by
    apply (Response.iff a.probe ?_).mpr (bit_out (b := bit) a.install.state rfl)
    change op {} _ [env.val,F.lit19.val] = _
    rw [envEq,spelling]
    exact node_eq r706 (both_ok a.live (text_clean _))
  refine .red_spec_binding_inst env tail st cx F.codetype_eval_0 F.None_0
    program F.nil_0 _ pick ?_
  refine .red_spec_binding_inst_1_not_function env st cx F.codetype_eval_0
    program F.nil_0 _ differ ?_
  refine .red_spec_binding_inst_3 F.true_0 env st cx F.codetype_eval_0 F.None_0
    program F.nil_0 F.nil_0 F.nil_0 (F.out_void_1 st) _ ?_ functions
    (.red_spec_binding_inst_function_decls_nil _ _ _ _ _) ?_
  · unfold choose
    rw [ite_eq_left rfl]
  refine .red_spec_binding_inst_4 F.true_0 env st st cx F.codetype_eval_0 F.None_0
    program F.nil_0 F.nil_0 _ ?_
  refine .red_spec_binding_inst_5 (F.out_ter_2 st (Branch.bit bit)) env st cx F.codetype_eval_0
    F.None_0 program F.nil_0 F.nil_0 F.true_0 _ args ?_
  refine .red_spec_binding_inst_6_no_arguments env st st cx F.codetype_eval_0 F.None_0
    program F.nil_0 F.nil_0 F.true_0 (Branch.bit bit) _ (fun h => differ h.1) ?_
  refine .red_spec_binding_inst_8 st env cx program F.true_0 _ ?_
  rw [variables,strictEq,show F.true_0 = Branch.bit true from Subtype.ext true_bit]
  exact a.install.run envEq

theorem Plan.response (a : Plan cfg st cx program.val l xs strict bit post) :
    Response cfg st cx (binding program.val) (normalOut post.val emptyRV) :=
  ⟨⟨_,_,binding_eq a.declarations.clean,Catch.void_eq a.install.final,a.run⟩,
    fun child code => a.force child code⟩

theorem Plan.exact (a : Plan cfg st cx program.val l xs strict bit post) :
    Execution.Derives cfg (.expr st cx (evalBinding program) out) ↔
      out = F.out_void_1 post := by
  refine ⟨fun run => Subtype.ext ?_,?_⟩
  · exact (a.force run (binding_eq a.declarations.clean)).trans (Catch.void_eq a.install.final).symm
  · rintro rfl
    exact a.run

end JsProof.JSCert.Typed.Invariant.Local
