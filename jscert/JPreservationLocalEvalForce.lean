import JPreservationLocalEvalRun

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


theorem Entry.afterChoice (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (valid : task.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_entering_eval_code_1"
      [evalBody program.val src.val,task.val,flag (strict || caller)]) :
    Execution.Derives cfg (.expr post inner task out) := by
  cases at_spec_entering_eval_code_1 run code (quiet rfl) with
  | red_spec_entering_eval_code_1 flag path entered current receipt _ _ bd next _
      allocated selected init more =>
    obtain ⟨source,continuation,flagEq⟩ := triple (unwrap r687 code).2
    obtain ⟨same,chosen,_⟩ := a.layout.unique flagEq allocated selected
    rw [same,chosen] at init more
    have body : bd = F.funcbody_intro_2 program src := Subtype.ext
      (source.trans (a.plan.declarations.body string).symm)
    rw [body,a.plan.declarations.select string] at init
    have complete := a.plan.force init (binding_eq a.plan.declarations.clean)
    apply resume_force a.plan.install.final more
    change op {} _ [receipt.val,next.val] = _
    rw [complete,continuation]
    exact node_eq r688 (both_ok
      (Outcome.clean (.terminated a.plan.install.final (.normal .empty))) valid)

theorem Entry.force (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (valid : task.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_entering_eval_code"
      [yes,evalBody program.val src.val,task.val]) :
    Execution.Derives cfg (.expr post inner task out) := by
  cases at_spec_entering_eval_code run code (quiet rfl) with
  | red_spec_entering_eval_code flag context _ _ direct bd next _ selected allocated child =>
    obtain ⟨directEq,source,continuation⟩ := triple (unwrap r686 code).2
    have body : bd = F.funcbody_intro_2 program src := Subtype.ext
      (source.trans (a.plan.declarations.body string).symm)
    rw [body,a.chosen string directEq] at selected
    unfold choose at allocated
    rw [ite_eq_left (show holds direct from directEq)] at allocated
    subst context
    apply a.afterChoice string valid child
    change op {} _ [bd.val,next.val,flag.val] = _
    rw [source,continuation,selected]
    exact node_eq r687 (three_ok (a.plan.declarations.body_ok string) valid
      (Branch.boolean_clean _))

theorem Entry.iff (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (call : direct.val = yes) (valid : task.val.ok = true) :
    Execution.Derives cfg (.expr st cx (enter direct program src task) out) ↔
    Execution.Derives cfg (.expr post inner task out) := by
  refine ⟨fun run => a.force string valid run ?_,a.run string call⟩
  change op {} _ [direct.val,(F.funcbody_intro_2 program src).val,task.val] = _
  rw [call,a.plan.declarations.body string]
  exact node_eq r686 (three_ok yes_clean (a.plan.declarations.body_ok string) valid)

end JsProof.JSCert.Typed.Invariant.Local
