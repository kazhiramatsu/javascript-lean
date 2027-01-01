import JPreservationLocalEvalText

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

structure Parsed (cfg : Input) (cx : Ctx) (caller : Bool)
    (src : E .t_string) (program : E .t_prog) : Prop where
  string : src.val.ok = true
  flag : Execution.validEvalFlag (Branch.bit true) cx (Branch.bit caller)
  reads : parses cfg src (Branch.bit caller) program

theorem Entry.parsed (a : Entry cfg st cx caller program.val strict lex frame inner l xs hit post) (ok : src.val.ok = true)
    (match_ : parseEntry cfg src.val (flag caller) = some (some program.val)) :
    Parsed cfg cx caller src program := by
  refine ⟨ok,?_,match_⟩
  unfold Execution.validEvalFlag Execution.evalMode
  have observed : (F.execution_ctx_strict_1 cx).val = flag caller :=
    (compute_eq (k := "execution_ctx_strict") (xs := [cx.val]) (v := cx.val.atN 3) r189
      (single_ok (a.layout.caller.clean a.layout.start)) rfl).trans a.mode
  rw [observed]
  cases caller <;> rfl

theorem Parsed.unique {b : E .t_bool} {q : E .t_prog}
    (parsed : Parsed cfg cx caller src program)
    (mode : Execution.validEvalFlag (Branch.bit true) cx b)
    (valid : parses cfg src b q) : q = program := by
  have same := Execution.evalMode_unique mode parsed.flag
  rw [same] at valid
  exact Subtype.ext (Option.some.inj (Option.some.inj (valid.symm.trans parsed.reads)))

theorem Parsed.afterArg (parsed : Parsed cfg cx caller src program)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval_1" [yes,src.val]) :
    Execution.Derives cfg (.expr st cx (directCall program src) out) := by
  cases at_spec_call_global_eval_1 run code (quiet rfl) with
  | red_spec_call_global_eval_1_not_string _ _ _ v bad =>
    exact False.elim (bad (argument_type parsed.string (pair_args (unwrap r599 code).2).2))
  | red_spec_call_global_eval_1_string_not_parse raw mode _ _ use _ fail flag _ =>
    obtain ⟨directEq,source⟩ := pair_args (unwrap r599 code).2
    have textEq := argument_source (name := raw) parsed.string source
    rw [show use = Branch.bit true from Subtype.ext directEq] at flag
    rw [textEq] at fail
    exact False.elim (Execution.eval_exclusive flag parsed.flag fail parsed.reads)
  | red_spec_call_global_eval_1_string_parse raw mode tree _ _ use _ parsed' selected child =>
    obtain ⟨directEq,source⟩ := pair_args (unwrap r599 code).2
    have textEq := argument_source (name := raw) parsed.string source
    rw [show use = Branch.bit true from Subtype.ext directEq] at selected child
    rw [textEq] at parsed' child
    rw [parsed.unique selected parsed'] at child
    exact child

theorem Parsed.decompose (parsed : Parsed cfg cx caller src program)
    (valid : actuals.val.ok = true) (start : actuals.val = ls (src.val :: xs'))
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_call_global_eval" [yes,actuals.val]) :
    Execution.Derives cfg (.expr st cx (directCall program src) out) := by
  cases at_spec_call_global_eval run code (quiet rfl) with
  | red_spec_call_global_eval _ _ d args word _ picks child =>
    obtain ⟨directEq,argsEq⟩ := pair_args (unwrap r598 code).2
    have chosen := (first_arg (word := word) ((congrArg T.ok argsEq).trans valid) (argsEq.trans start)).mp picks
    apply parsed.afterArg child
    change op {} _ [d.val,word.val] = _
    rw [directEq,chosen]
    exact node_eq r599 (both_ok yes_clean parsed.string)

end JsProof.JSCert.Typed.Invariant.Local
