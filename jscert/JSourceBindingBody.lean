import JSourceBindingSlots

/-! The body string records spelling. Strictness, non-emptiness and the
program choice follow from the actual program, independently of spelling. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}

def functionBody (cmds : List Param.Command) (source : E .t_string) :=
  F.funcbody_intro_2 (code cmds) source

theorem function_ok (cmds : List Param.Command) (ok : source.val.ok = true) :
    (functionBody cmds source).val.ok = true := by
  rw [functionBody,(declarations cmds).body ok]
  exact (declarations cmds).body_ok ok

theorem program_eq (cmds : List Param.Command) (ok : source.val.ok = true) :
    F.funcbody_prog_1 (functionBody cmds source) = code cmds :=
  (declarations cmds).select ok

theorem strict (cmds : List Param.Command) (ok : source.val.ok = true) :
    F.funcbody_is_strict_1 (functionBody cmds source) = F.true_0 := by
  apply Subtype.ext
  change op {} "funcbody_is_strict" [(functionBody cmds source).val] = _
  rw [compute_eq (v := ((functionBody cmds source).val.atN 0).atN 0)
    r291 (single_ok (function_ok cmds ok)) rfl,true_bit,functionBody,(declarations cmds).body ok]
  exact (declarations cmds).first

theorem not_empty (cmds : List Param.Command) (ok : source.val.ok = true) :
    ¬holds (F.funcbody_empty_1 (functionBody cmds source)) := by
  change op {} "funcbody_empty" [(functionBody cmds source).val] ≠ yes
  rw [compute_eq (v := flag (((functionBody cmds source).val.atN 0).atN 1 == nilV))
    r289 (single_ok (function_ok cmds ok)) rfl,functionBody,(declarations cmds).body ok,code_eq]
  change no ≠ yes
  intro eq
  cases eq

theorem function_slots (cmds : List Param.Command) (ok : source.val.ok = true)
    (outer : scope.val.ok = true) :
    Slots (seed scope ArgObject.formal (functionBody cmds source)).val
      scope.val (functionBody cmds source).val :=
  seed_slots outer (function_ok cmds ok)

theorem function_entry (cmds : List Param.Command) (ok : source.val.ok = true) :
    EvalDeclarations (F.funcbody_prog_1 (functionBody cmds source)).val [] true := by
  rw [program_eq cmds ok]
  exact declarations cmds

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.function_ok
#print axioms JsProof.JSCert.Source.Binding.program_eq
#print axioms JsProof.JSCert.Source.Binding.strict
#print axioms JsProof.JSCert.Source.Binding.not_empty
#print axioms JsProof.JSCert.Source.Binding.function_slots
#print axioms JsProof.JSCert.Source.Binding.function_entry
