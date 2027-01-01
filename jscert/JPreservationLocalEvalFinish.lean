import JPreservationLocalEvalExit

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

theorem EvalExit.selected (h : EvalExit post.val r q) (state : StateOK post.val)
    (step : Step cfg .spec_call_global_eval_3 (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval_3" [done post.val r]) :
    out.val = done post.val q := by
  cases step with
  | red_spec_call_global_eval_3_normal_value _ u _ w =>
    exact h.normal_value (post := u) (word := w) state (singleton (unwrap r601 code).2)
  | red_spec_call_global_eval_3_normal_empty _ u _ value _ blank =>
    exact h.normal_empty (post := u) state blank (singleton (unwrap r601 code).2)
  | red_spec_call_global_eval_3_throw _ u _ value tag =>
    exact h.throwing (post := u) state tag (singleton (unwrap r601 code).2)

theorem EvalExit.produced (h : EvalExit post.val r q) (cfg : Input) (st : St) (cx : Ctx)
    (state : StateOK post.val) (seen : out.val = done post.val r) :
    ∃ answer, Execution.Derives cfg (.expr st cx (F.spec_call_global_eval_3_1 out) answer) ∧
      answer.val = done post.val q := by
  cases h with
  | @value v valid =>
    let value : E .t_value := ⟨v,valid.typed⟩
    have receipt : (F.out_ter_2 post value).val = normalOut post.val v := by
      have raw : Value post.val (asVal v) := by rw [Value_asVal valid]; exact valid
      exact (emit_value state raw).trans (by rw [Value_asVal valid])
    rw [show out = F.out_ter_2 post value from Subtype.ext (seen.trans receipt.symm)]
    exact ⟨_,.red_spec_call_global_eval_3_normal_value _ _ _ _,receipt⟩
  | empty =>
    have resultOk : Result post.val (result "normal" emptyRV) := .normal .empty
    let recd : E .t_res := ⟨_,resultOk.typed state⟩
    have kind : F.res_type_1 recd = F.restype_normal_0 :=
      Subtype.ext ((compute_eq (k := "res_type") (xs := [result "normal" emptyRV])
        (v := atom "restype_normal") r476 (single_ok (resultOk.clean state)) rfl).trans
          Labeled.normal_type.symm)
    have blank : F.res_value_1 recd = F.resvalue_empty_0 :=
      Subtype.ext ((compute_eq (k := "res_value") (xs := [result "normal" emptyRV])
        (v := emptyRV) r477 (single_ok (resultOk.clean state)) rfl).trans Script.empty_slot.symm)
    have actual : (F.out_ter_2 post recd).val = normalOut post.val emptyRV :=
      emit state resultOk
    rw [show out = F.out_ter_2 post recd from Subtype.ext (seen.trans actual.symm)]
    exact ⟨_,.red_spec_call_global_eval_3_normal_empty _ _ _ _ kind blank,
      EvalExit.empty.normal_empty (post := post) state blank actual⟩
  | @raised v valid =>
    have resultOk : Result post.val (result "throw" v) := .raised valid
    let recd : E .t_res := ⟨_,resultOk.typed state⟩
    have tag : F.res_type_1 recd = F.restype_throw_0 := Subtype.ext (Catch.throw_type state valid)
    have actual : (F.out_ter_2 post recd).val = done post.val (result "throw" v) :=
      emit state resultOk
    rw [show out = F.out_ter_2 post recd from Subtype.ext (seen.trans actual.symm)]
    exact ⟨_,.red_spec_call_global_eval_3_throw _ _ _ _ tag,
      (EvalExit.raised valid).throwing (post := post) state tag actual⟩

end JsProof.JSCert.Typed.Invariant.Local
