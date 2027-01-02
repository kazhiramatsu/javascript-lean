import JSourceDefaultCallDecision

/-! Source examples for the call comparison. The false value from the
first invocation must not survive into the missing argument of the
second invocation. A loop whose update cannot reset the condition lies
outside the accepted language. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}
  {u t d l : T} {xs : List T}
  {ws : List Flow.Val} {recv' : E .t_value} {next : St} {u' : Flow.Val}
  {inputs : List (List Flow.Val)} {answers : List Flow.Val} {subject : Flow.Val}
  {left right : String} {p q : List Param.Command}

theorem loop_invariant (cfg : Input) :
    Same cfg Param.example Param.twin :=
  (correct cfg (left := Param.example) (right := Param.twin)
    (verdict := .equivalent) (by kernel_rfl)).2

theorem missing (cfg : Input) :
    Different cfg Param.example Param.constantFalse [] :=
  ((correct cfg (left := Param.example) (right := Param.constantFalse)
    (verdict := .different []) (by kernel_rfl)).2).1

theorem truthy (cfg : Input) :
    Different cfg Param.example "export function run(x) { return x; }" [Flow.flag true] :=
  ((correct cfg (left := Param.example) (right := "export function run(x) { return x; }")
    (verdict := .different [Flow.flag true]) (by kernel_rfl)).2).1

theorem reset_then_omit (cfg : Input) (caller : Ctx) (answers : List Flow.Val) :
    Observed cfg Param.example caller plain [[Flow.flag true],[]] answers ↔
      answers = [Flow.flag false,.undef] := by
  have support : Inputs [[Flow.flag true],[]] := by
    intro vs mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact probe .keep .clear _ (.head _)
    · exact probe .keep .keep _ rest
  exact observed_iff cfg Param.parsed plain_ok support caller answers

theorem no_leak (cfg : Input) :
    ¬Observed cfg Param.example Binding.caller plain [[Flow.flag true],[]] [Flow.flag false,Flow.flag false] := by
  rw [reset_then_omit]
  intro eq
  cases eq

theorem spin_rejected (cfg : Input) (caller : Ctx) (recv : E .t_value)
    (inputs : List (List Flow.Val)) (answers : List Flow.Val) :
    ¬ Observed cfg "export function run(x) { for (; x; x = true) { } return x; }" caller recv inputs answers :=
  rejected Param.potential_spin

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.loop_invariant
#print axioms JsProof.JSCert.Source.DefaultCall.missing
#print axioms JsProof.JSCert.Source.DefaultCall.truthy
#print axioms JsProof.JSCert.Source.DefaultCall.reset_then_omit
#print axioms JsProof.JSCert.Source.DefaultCall.no_leak
#print axioms JsProof.JSCert.Source.DefaultCall.spin_rejected
