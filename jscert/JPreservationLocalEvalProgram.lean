import JPreservationLocalEvalIntercept

/-!
Invoke the very same program in the binding and the executable stages.
The continuation starts from the post-binding state. A completion is
mapped only after executing the program, with no restoration of effects.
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

variable {frame : St} {inner : Ctx} {lex : Path} {text : E .t_string}
variable {c : T}
variable {caller hit : Bool} {src : E .t_string} {task : Expression}

variable {direct : E .t_bool}

variable {r q : T} {record : E .t_res} {word : E .t_value}

variable {items : List T}

def continuation (program : E .t_prog) := F.spec_call_global_eval_2_1 program

theorem continuation_eq (clean : program.val.ok = true) :
    (continuation program).val = .node "spec_call_global_eval_2" [program.val] :=
  node_eq r600 (single_ok clean)

theorem continuation_clean (clean : program.val.ok = true) : (continuation program).val.ok = true := by
  rw [continuation_eq clean,T.ok]
  exact single_ok clean

theorem EvalExit.program_force (h : EvalExit t r q)
    (work : Script.Series.Plan cfg st cx items t r)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval_2" [Script.Series.top strict items]) :
    out.val = done t q := by
  cases at_spec_call_global_eval_2 run code (quiet rfl) with
  | red_spec_call_global_eval_2 receipt _ _ program _ action finish =>
    have prior := work.force (strict := strict) action (singleton (unwrap r600 code).2)
    let end_ : St := ⟨t,work.asBlock.effect.typed⟩
    exact (h.exact (post := end_) work.asBlock.effect.final prior).mp finish

theorem EvalExit.program_iff (h : EvalExit t r q)
    (work : Script.Series.Plan cfg st cx items t r)
    (clean : program.val.ok = true) (code : program.val = Script.Series.top strict items) :
    Execution.Derives cfg (.expr st cx (continuation program) out) ↔ out.val = done t q := by
  refine ⟨fun run => h.program_force (strict := strict) work run ?_,?_⟩
  · rw [continuation_eq clean,code]
  intro observed
  let end_ : St := ⟨t,work.asBlock.effect.typed⟩
  let prior := F.out_ter_2 end_ ⟨r,h.before.typed work.asBlock.effect.final⟩
  have seen : prior.val = done t r := emit work.asBlock.effect.final h.before
  refine .red_spec_call_global_eval_2 prior st cx program out ?_ ?_
  · exact (work.execution_iff (strict := strict) code).mpr seen
  · exact (h.exact (post := end_) work.asBlock.effect.final (receipt := prior) seen).mpr observed

def directCall (program : E .t_prog) (src : E .t_string) :=
  enter (Branch.bit true) program src (continuation program)

theorem Entry.eval_iff (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (code : program.val = Script.Series.top strict items)
    (work : Script.Series.Plan cfg post inner items t r) (exit : EvalExit t r q) :
    Execution.Derives cfg (.expr st cx (directCall program src) out) ↔
      out.val = done t q :=
  (a.iff string (direct := Branch.bit true) rfl
    (continuation_clean a.plan.declarations.clean)).trans
      (exit.program_iff work a.plan.declarations.clean code)

theorem Entry.eval_exists (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (string : src.val.ok = true) (code : program.val = Script.Series.top strict items)
    (work : Script.Series.Plan cfg post inner items t r) (exit : EvalExit t r q) :
    ∃ out, Execution.Derives cfg (.expr st cx (directCall program src) out) ∧ out.val = done t q := by
  let end_ : St := ⟨t,work.asBlock.effect.typed⟩
  let out := F.out_ter_2 end_ ⟨q,exit.after.typed work.asBlock.effect.final⟩
  have seen : out.val = done t q := emit work.asBlock.effect.final exit.after
  exact ⟨out,(a.eval_iff string code work exit).mpr seen,seen⟩

end JsProof.JSCert.Typed.Invariant.Local
