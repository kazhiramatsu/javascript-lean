import JPreservationLocalEvalRoot

/-!
A parser witness for one eval text at one mode. Its tree is calculated
from statements before proving any output. Other table entries need
not be trusted for this lookup.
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

open Script (Prog)
open Script.Global (entry entry_context prepare globalLoc globalEnv_clean)
open Script.Series (Ready Entries top)
variable {file : Prog}

def configure (config : Input) (text : T) (strict : Bool) (items : List T) : Input :=
  ⟨(text,flag strict,some (top strict items)) :: config.parses⟩

def invocation (strict : Bool) (src : E .t_string) (out : Out) :=
  Judgment.expr F.state_initial_0 (entry strict) (callEval (singleArg src)) out

structure Receipt (cfg : Input) (strict : Bool) (src : E .t_string)
    (file : Prog) (items : List T) (t r q : T) (out : Out) : Prop where
  aligned : Ready file strict items
  parsed : Parsed cfg (entry strict) strict src (prepare file)
  work : Script.Series.Plan cfg (evalStart strict) (evalCaller strict) items t r
  exit : EvalExit t r q
  executed : Execution.Derives cfg (invocation strict src out)
  result : out.val = done t q
  unique : ∀ alt, Execution.Derives cfg (invocation strict src alt) → alt = out

theorem receipt (ready : Ready file strict items) (clean : src.val.ok = true)
    (work : Script.Series.Plan cfg (evalStart strict) (evalCaller strict) items t r)
    (exit : EvalExit t r q)
    (parse : parseEntry cfg src.val (flag strict) = some (some (top strict items))) :
    ∃ out, Receipt cfg strict src file items t r q out := by
  obtain ⟨_,_,a⟩ := no_variables cfg (ready_declarations ready work.entries)
  have success := a.parsed clean (by rw [ready.annotated]; exact parse)
  obtain ⟨o,run,seen⟩ := a.call_exists success ready.annotated work exit
  refine ⟨o,ready,success,work,exit,run,seen,?_⟩
  intro alt child
  exact Subtype.ext (((a.call_iff success ready.annotated work exit).mp child).trans seen.symm)

theorem configured (base : Input) (ready : Ready file strict items)
    (clean : src.val.ok = true)
    (work : Script.Series.Plan (configure base src.val strict items)
      (evalStart strict) (evalCaller strict) items t r) (exit : EvalExit t r q) :
    ∃ out, Receipt (configure base src.val strict items) strict src file items t r q out := by
  apply receipt ready clean work exit
  have parse : parseEntry
      ⟨(src.val,flag strict,some (prepare file).val) :: base.parses⟩
      src.val (flag strict) = some (some (prepare file).val) := first_entry src strict (prepare file) base
  rw [ready.annotated] at parse
  exact parse

theorem Receipt.iff (h : Receipt cfg strict src file items t r q out) (alt : Out) :
    Execution.Derives cfg (invocation strict src alt) ↔ alt.val = done t q := by
  refine ⟨fun run => (congrArg Subtype.val (h.unique alt run)).trans h.result,?_⟩
  intro eq
  rw [show alt = out from Subtype.ext (eq.trans h.result.symm)]
  exact h.executed

end JsProof.JSCert.Typed.Invariant.Local
