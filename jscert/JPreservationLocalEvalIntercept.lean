import JPreservationLocalEvalFinish

/-!
The last step of eval intercepts throws. Its tag and terminal payload
permit ordinary bypass analysis on normal completions, but not throws.
For throws we instead prove the interception guard itself and use the
guarded dispatch theorem to include every possible expression rule.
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

theorem eval_intercepted (state : StateOK post.val) (value : Value post.val v)
    (code : e.val = .node "spec_call_global_eval_3" [done post.val (result "throw" v)]) :
    holds (F.abort_intercepted_expr_1 e) := by
  change op {} _ [e.val] = yes
  rw [code]
  have ok : (T.node "spec_call_global_eval_3" [done post.val (result "throw" v)]).ok = true := by
    rw [T.ok]
    exact single_ok (Outcome.clean (.terminated state (.raised value)))
  exact compute_eq r75 (single_ok ok) rfl

theorem eval_throws (state : StateOK post.val) (value : Value post.val v)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval_3" [done post.val (result "throw" v)]) :
    Step cfg .spec_call_global_eval_3 (.expr st cx e out) := by
  have restricted : ¬ Routing.Uncaught (.expr st cx e out) :=
    fun no => no (eval_intercepted state value code)
  cases run with
  | @infer _ xs rule children =>
    obtain ⟨i,mem,act⟩ := Routing.execution_intercepted_cases rule
      (by change e.val.tag ≠ ""; rw [code]; exact (by decide : ("spec_call_global_eval_3" : String) ≠ "")) restricted
    change i ∈ Routing.candidates e.val.tag at mem
    have options : Routing.candidates "spec_call_global_eval_3" = [23,24] := by decide +kernel
    rw [code,show (T.node "spec_call_global_eval_3"
      [done post.val (result "throw" v)]).tag = "spec_call_global_eval_3" from rfl,options] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact family23 act children (k := "spec_call_global_eval_3") code
    · exact family24 act children (k := "spec_call_global_eval_3") code

theorem EvalExit.forced (h : EvalExit post.val r q) (state : StateOK post.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval_3" [done post.val r]) :
    out.val = done post.val q := by
  refine h.selected (cfg := cfg) (st := st) (cx := cx) (e := e) state ?_ code
  cases h with
  | empty => exact at_spec_call_global_eval_3 run code (quiet_normal rfl state .empty)
  | value valid => exact at_spec_call_global_eval_3 run code (quiet_normal rfl state (.value valid))
  | raised valid => exact eval_throws state valid run code

theorem EvalExit.exact {receipt : Out} (h : EvalExit post.val r q) (state : StateOK post.val)
    (seen : receipt.val = done post.val r) :
    Execution.Derives cfg (.expr st cx (F.spec_call_global_eval_3_1 receipt) out) ↔
      out.val = done post.val q := by
  refine ⟨fun run => h.forced state run ?_,?_⟩
  · change op {} _ [receipt.val] = _
    rw [seen]
    exact node_eq r601 (single_ok (Outcome.clean (.terminated state h.before)))
  · intro eq
    obtain ⟨answer,run,right⟩ := h.produced cfg st cx state seen
    rw [show out = answer from Subtype.ext (eq.trans right.symm)]
    exact run

end JsProof.JSCert.Typed.Invariant.Local
