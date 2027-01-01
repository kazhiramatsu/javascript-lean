import JPreservationLocalEvalEntry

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

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

variable {direct : E .t_bool}


theorem Entry.chosen (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (call : direct.val = yes) :
    F.sym1019 (F.funcbody_is_strict_1 (F.funcbody_intro_2 program src))
      (F.sym39 direct (F.execution_ctx_strict_1 cx)) = Branch.bit (strict || caller) := by
  have decl := a.plan.declarations
  apply Subtype.ext
  change op {} "||" [op {} "funcbody_is_strict" [(F.funcbody_intro_2 program src).val],
    op {} "&&" [direct.val,op {} "execution_ctx_strict" [cx.val]]] = _
  rw [decl.body string,compute_eq (v := program.val.atN 0) r291
    (single_ok (decl.body_ok string)) rfl,decl.first,
    compute_eq (v := cx.val.atN 3) r189 (single_ok (a.layout.caller.clean a.layout.start)) rfl,
    a.mode,call,directAnd,flagsOr]
  rfl

def enter (direct : E .t_bool) (program : E .t_prog) (src : E .t_string) (task : Expression) :=
  F.spec_entering_eval_code_3 direct (F.funcbody_intro_2 program src) task

theorem Entry.run (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (call : direct.val = yes)
    (resume : Execution.Derives cfg (.expr post inner task out)) :
    Execution.Derives cfg (.expr st cx (enter direct program src task) out) := by
  refine .red_spec_entering_eval_code (Branch.bit (strict || caller)) cx st cx direct
    (F.funcbody_intro_2 program src) task out (a.chosen string call).symm ?_ ?_
  · unfold choose
    rw [ite_eq_left (show holds direct from call)]
  refine .red_spec_entering_eval_code_1 (Branch.bit (strict || caller)) lex frame inner
    (F.out_void_1 post) st cx (F.funcbody_intro_2 program src) task out
    a.layout.alloc a.layout.select ?_ ?_
  · rw [a.plan.declarations.select string]
    exact a.plan.run
  · exact .red_spec_entering_eval_code_2 _ _ _ _ _ resume

theorem resume_force {u : St}
    (finished : StateOK post.val) (run : Execution.Derives cfg (.expr u inner e out))
    (code : e.val = .node "spec_entering_eval_code_2" [normalOut post.val emptyRV,task.val]) :
    Execution.Derives cfg (.expr post inner task out) := by
  cases at_spec_entering_eval_code_2 run code (quiet_normal rfl finished .empty) with
  | red_spec_entering_eval_code_2 _ _ entered next _ child =>
    obtain ⟨completed,eq⟩ := pair_args (unwrap r688 code).2
    rw [show entered = post from Subtype.ext (Catch.void_input completed),
      show next = task from Subtype.ext eq] at child
    exact child

end JsProof.JSCert.Typed.Invariant.Local
