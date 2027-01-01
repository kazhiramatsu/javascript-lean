import JPreservationLocalEvalReceipt
import JPreservationBridgeForRead
import JPreservationBridgeWithRead

/-!
Given a Test262 completion-flow comparison at the script boundary,
run the same checked body through the ES5 direct-eval entry instead.
Each assertion starts from an independent initial state. The parser
table holds the annotated AST for exactly the recovered UTF-16 input
and caller mode. This makes the parser premise explicit. It does not
certify an external parser or model execution of the harness itself.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
open Concrete Total Total.Heap Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Assertion Observation Scalar)
open Local (evalStart evalCaller evalAddress eval_state eval_context_ok eval_alloc configure)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {file : Prog} {strict : Bool} {a : Assertion} {obs : Observation}
  {o executed : Out} {f g : Fragment} {tests : List Assertion} {events : List Observation}

theorem valid_text {units : Values.Text} {ts : Completions.Tokens}
    (h : Completions.nested units = some ts) : Values.Text.Valid units := by
  unfold Completions.nested at h
  obtain ⟨_,ascii,_⟩ := GeneratorMeta.unpack h
  have allowed := ScopeEval.allowed ascii
  intro n mem
  exact Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp allowed n mem)) (by decide : 128 < 65536)

theorem scalar_exit {t : T} {old : Option Scalar} (state : StateOK t)
    (resultOk : Result t (result "normal" (slot old))) :
    Local.EvalExit t (result "normal" (slot old)) (result "normal" (scalar (old.getD .undef))) := by
  cases old with
  | none => exact .empty
  | some x =>
    apply Local.EvalExit.value
    rcases terminal_cases resultOk with ⟨v,ok,equal⟩ | ⟨bad,_⟩
    · have raw : scalar x = asVal v := congrArg (fun t => t.atN 1) equal
      rw [Shape.normal_stable ok state] at raw
      rw [← raw] at ok
      cases ok with
      | value valid => exact valid
      | reference ref => cases ref
    · exact False.elim (bad rfl)

def Replay (cfg : Input) (strict : Bool) (a : Assertion) (file : Prog)
    (script executed : Out) : Prop :=
  ∃ (src : E .t_string) (items : List T) (t r : T), src.val = units a.text ∧
    (∃ value : Scalar, observe (script.val.atN 1) = scalar value) ∧
    Local.Receipt (configure cfg src.val strict items) strict src file items t r
      (result "normal" (observe (script.val.atN 1))) executed

theorem Replay.observed (h : Replay cfg strict a file o executed) :
    (executed.val.atN 1).atN 1 = observe (o.val.atN 1) := by
  obtain ⟨_,_,_,_,_,⟨value,obs⟩,receipt⟩ := h
  rw [receipt.result,obs]
  rfl

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Direct
