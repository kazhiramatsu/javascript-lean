import FlowBinaryHoist
import FlowBinaryException

/-!
Only the observed success or the expected exception allows another
statement to run. The same-value comparison evaluates its right operand
in the world produced by the left one. A rejectIf guard accepts
all falsy values, while a bare assertion expects exactly true.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {code : Term} {k : V → Code Unit} {test : V → Bool} {a : Statement}

def success (code : Term) (k : V → Code Unit) : Code Unit :=
  code.bind fun
    | .ok value => k value
    | .error _ => .blocked "unexpected operator exception"

theorem success_iff :
    Flow.Runs sys (success code k) h () t ↔
    ∃ v u, Flow.Runs sys code h (.ok v) u ∧ Flow.Runs sys (k v) u () t := by
  rw [success,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,u,ran,next⟩
    cases r with
    | ok v => exact ⟨v,u,ran,next⟩
    | error => cases next
  · rintro ⟨_,_,ran,next⟩
    exact ⟨_,_,ran,next⟩

def observe (code : Term) (test : V → Bool) :=
  success code fun v => Flow.ObjectEffect.require (test v)

theorem observe_iff : Flow.Runs sys (observe code test) h () t ↔
    ∃ v, Flow.Runs sys code h (.ok v) t ∧ test v = true := by
  rw [observe,success_iff]
  constructor
  · rintro ⟨_,_,ran,accepted⟩
    obtain ⟨ok,rfl⟩ := Flow.ObjectEffect.require_iff.mp accepted
    exact ⟨_,ran,ok⟩
  · rintro ⟨_,ran,ok⟩
    exact ⟨_,_,ran,Flow.ObjectEffect.require_iff.mpr ⟨ok,rfl⟩⟩

def command (strict : Bool) : Statement → Code Unit
  | .hoisted .. | .declare _ none => .done ()
  | .declare x (some init) => success (expr strict init) (install x)
  | .evaluate e => success (expr strict e) fun _ => .done ()
  | .rejectIf p _ => observe (expr strict p) fun v => !ObjectBox.truth v
  | .check e => observe (expr strict e) fun v => decide (v = flag true)
  | .same positive x y => success (expr strict x) fun a =>
    observe (expr strict y) fun b => decide (decide (a = b) = positive)
  | .raisesUser name body => checkUser name (expr strict body)
  | .tolerated e body .. => expectFault (expr strict body) e true
  | .raises e body | .caught e body .. => expectFault (expr strict body) e false

theorem command_iff :
    Flow.Runs sys (command strict a) h () t ↔ Passed strict h t a := by
  cases a with
  | hoisted => exact Flow.Runs.done_iff.trans (and_iff_right rfl)
  | declare x init =>
    cases init with
    | none => exact Flow.Runs.done_iff.trans (and_iff_right rfl)
    | some e =>
      rw [command,success_iff,Passed]
      exact exists_congr fun _ => exists_congr fun _ => and_congr expr_iff install_iff
  | evaluate e =>
    rw [command,success_iff,Passed]
    constructor
    · rintro ⟨v,_,ran,done⟩; cases done; exact ⟨v,expr_iff.mp ran⟩
    · rintro ⟨_,ran⟩; exact ⟨_,_,expr_iff.mpr ran,.done⟩
  | rejectIf =>
    rw [command,observe_iff,Passed]
    exact exists_congr fun _ => and_congr expr_iff (by simp)
  | check e =>
    rw [command,observe_iff,Passed]
    constructor
    · rintro ⟨v,ran,ok⟩
      cases of_decide_eq_true ok
      exact expr_iff.mp ran
    · intro ran
      exact ⟨_,expr_iff.mpr ran,decide_eq_true rfl⟩
  | same positive x y =>
    rw [command,success_iff,Passed]
    constructor
    · rintro ⟨_,_,first,more⟩
      obtain ⟨_,second,observed⟩ := observe_iff.mp more
      exact ⟨_,_,_,expr_iff.mp first,expr_iff.mp second,of_decide_eq_true observed⟩
    · rintro ⟨_,_,_,first,second,observed⟩
      exact ⟨_,_,expr_iff.mpr first,observe_iff.mpr ⟨_,expr_iff.mpr second,decide_eq_true observed⟩⟩
  | raisesUser => exact user_matches
  | raises | caught => exact raises_iff
  | tolerated => exact tolerated_iff

theorem step_iff :
    Flow.VM.Trace expansion (Flow.VM.start (command strict a) h)
      (Flow.VM.start (.done ()) t) ↔ advance strict h a = some t :=
  Flow.VM.execution_iff.trans <| command_iff.trans advance_iff.symm

end JsProof.Test262.BinaryComposition
