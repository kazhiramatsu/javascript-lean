import Test262DescriptorRecovery
import FlowDescriptorsFile

/-!
Execute descriptor actions in order. A partial write is visible to
the first matching handler. Normal completion proceeds to the next
action. An unexpected throw or an invalid store blocks the plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DescriptorControl
open Test262 Test262.Descriptors
open DescriptorScripts (V Store Action Statement)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper range : Bool}
  {a : DescriptorScripts.Action} {actions prior tail : List DescriptorScripts.Action}
  {src : String}

open DescriptorFlow (matchesError First)

def onResult (range : Bool) (result : Objects.Completion V) (rest : Code Unit) : Code Unit :=
  .read fun s => guarded (!s.extra.invalid) <|
    if matchesError range s result then .done ()
    else match result with
      | .normal _ => rest
      | _ => .blocked "wrong descriptor exception"

theorem branch {result : Objects.Completion V} {rest : Code Unit} :
    Runs sys (onResult range result rest) h () t ↔
      h.extra.invalid = false ∧
      ((matchesError range h result = true ∧ h = t) ∨
        ∃ v, result = .normal v ∧ Runs sys rest h () t) := by
  unfold onResult
  rw [Runs.read_iff,guarded_iff,Bool.not_eq_true']
  apply and_congr_right
  intro _
  cases hit : matchesError range h result with
  | true =>
    rw [ite_eq_left rfl,Runs.done_iff]
    constructor
    · exact fun ok => .inl ⟨rfl,ok.2⟩
    · rintro (⟨_,eq⟩ | ⟨_,rfl,_⟩)
      · exact ⟨rfl,eq⟩
      · cases hit
  | false =>
    rw [ite_eq_right (by decide : false ≠ true)]
    constructor
    · intro ran
      cases result with
      | normal v => exact .inr ⟨v,rfl,ran⟩
      | _ => cases ran
    · rintro (⟨bad,_⟩ | ⟨_,rfl,ran⟩)
      · cases bad
      · exact ran

def untilThrow (strict range : Bool) : List DescriptorScripts.Action → Code Unit
  | [] => .blocked "the descriptor callback completed normally"
  | a :: rest => (action strict a).bind fun result =>
    onResult range result (untilThrow strict range rest)

theorem first_iff :
    Runs sys (untilThrow strict range actions) h () t ↔ First strict range h actions t := by
  constructor
  · induction actions generalizing h with
    | nil => intro ran; cases ran
    | cons a as ih =>
      intro ran
      obtain ⟨r,u,step,continued⟩ := Runs.bind_iff.mp ran
      obtain ⟨valid,choice⟩ := branch.mp continued
      rcases choice with ⟨pass,rfl⟩ | ⟨_,rfl,more⟩
      · exact .stop (action_iff.mp step) valid pass
      · exact .next (action_iff.mp step) valid (ih more)
  · intro steps
    induction steps with
    | stop op valid pass =>
      exact Runs.bind_iff.mpr ⟨_,_,action_iff.mpr op,branch.mpr ⟨valid,.inl ⟨pass,rfl⟩⟩⟩
    | next op valid _ ih =>
      exact Runs.bind_iff.mpr ⟨_,_,action_iff.mpr op,branch.mpr ⟨valid,.inr ⟨_,rfl,ih⟩⟩⟩

theorem stop_iff :
    Runs sys (untilThrow strict false actions) h () t ↔
      DescriptorRecovery.Stopped strict h actions t :=
  first_iff.trans (DescriptorFlow.callback_iff.symm.trans DescriptorRecovery.stopped_iff)

theorem stopped_early {v : Objects.Completion V} (act : Runs sys (action strict a) h v t)
    (valid : t.extra.invalid = false) (expected : matchesError range t v = true)
    (suffix : List DescriptorScripts.Action) :
    Runs sys (untilThrow strict range (a :: suffix)) h () t :=
  first_iff.mpr (.stop (action_iff.mp act) valid expected)

end JsProof.JSCert.Registered.DescriptorControl
