import JPreservationLocalEvalParsed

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

variable {actuals : E (.seq .t_value)} {name : E .t_string} {xs' : List T}

def callEval (actuals : E (.seq .t_value)) :=
  F.spec_call_global_eval_2 (Branch.bit true) actuals

def singleArg (src : E .t_string) := F.sym47 (argument src) F.nil_0

theorem single_argument (valid : src.val.ok = true) : (singleArg src).val = ls [src.val] := by
  change op {} _ [(argument src).val,(@F.nil_0 .t_value).val] = _
  rw [argument_eq valid,nil_eq]
  exact compute_eq r47 (both_ok valid Catch.nil_ok) rfl

theorem single_clean (valid : src.val.ok = true) : (singleArg src).val.ok = true := by
  rw [single_argument valid]
  simp [ls,T.ok,valid]

theorem Parsed.call_iff (parsed : Parsed cfg cx caller src program)
    (valid : actuals.val.ok = true) (start : actuals.val = ls (src.val :: xs')) :
    Execution.Derives cfg (.expr st cx (callEval actuals) out) ↔
    Execution.Derives cfg (.expr st cx (directCall program src) out) := by
  refine ⟨fun run => parsed.decompose valid start run (node_eq r598 (both_ok yes_clean valid)),?_⟩
  intro run
  refine .red_spec_call_global_eval st cx (Branch.bit true) actuals (argument src) out
    ((first_arg valid start).mpr (argument_eq parsed.string)) ?_
  exact .red_spec_call_global_eval_1_string_parse src (Branch.bit caller) program st cx
    (Branch.bit true) out parsed.reads parsed.flag run

theorem Entry.call_iff (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (parsed : Parsed cfg cx caller src program)
    (code : program.val = Script.Series.top strict items)
    (work : Script.Series.Plan cfg post inner items t r) (exit : EvalExit t r q) :
    Execution.Derives cfg (.expr st cx (callEval (singleArg src)) out) ↔
      out.val = done t q :=
  (parsed.call_iff (single_clean parsed.string) (single_argument parsed.string)).trans
    (a.eval_iff parsed.string code work exit)

theorem Entry.call_exists (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post)
    (parsed : Parsed cfg cx caller src program)
    (code : program.val = Script.Series.top strict items)
    (work : Script.Series.Plan cfg post inner items t r) (exit : EvalExit t r q) :
    ∃ out, Execution.Derives cfg (.expr st cx (callEval (singleArg src)) out) ∧
      out.val = done t q := by
  obtain ⟨actual,run,done⟩ := a.eval_exists parsed.string code work exit
  exact ⟨actual,(parsed.call_iff (single_clean parsed.string) (single_argument parsed.string)).mpr run,done⟩

/-- A parser entry at this exact string and mode wins, even if a
subsequent entry disagrees. It is data, not a proof of parser correctness. -/
theorem first_entry (src : E .t_string) (caller : Bool) (program : E .t_prog) (cfg : Input) :
    parses ⟨(src.val,flag caller,some program.val) :: cfg.parses⟩ src (Branch.bit caller) program := by
  unfold parses parseEntry
  have eq : (Branch.bit caller).val = flag caller := rfl
  simp only [List.find?_cons,eq,(T.beq_iff _ _).mpr rfl,Bool.and_self]
  rfl

end JsProof.JSCert.Typed.Invariant.Local
