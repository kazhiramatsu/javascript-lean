import Test262RegExpGuardedLiterals
import Test262ThrowValueControl

/-! These try blocks have exactly one assertion expression. Its normal
value is undefined. A prior exception and a failed assertion both enter
the empty catch and retain the post-state. The claim about arbitrary
completions is conditional on obtaining a completion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpGuarded
open Objects
open Values (Text Datum Number)
open StringScripts (World State)
open Objects.RegExpContext (Rule Term)
open RegExpShortInput (unit leading Enough)
open RegExpTemplate (text)
open RegExpSteps (ops)

inductive End where
  | success
  | failed
  | thrown (error : Objects.Value)

inductive Payload where
  | undef
  | test262Error
  | prior (error : Objects.Value)

def closed (result : End) (t : H) : TryFlow.Action H Payload :=
  fun _ => some (match result with
    | .success => .normal (some .undef)
    | .failed => .thrown .test262Error
    | .thrown v => .thrown (.prior v),t)

def handler : TryFlow.Handler H Payload := fun _ h => some (.normal none,h)

def Continues (h t : H) (result : End) :=
  TryFlow.Execution .undef (closed result t) (some handler) none h (.normal (some .undef),t)

theorem caught {H : Type} (h t : H) (result : End) : Continues h t result := by
  apply TryFlow.run_iff.mp
  cases result <;> rfl

def assertion : Use → Datum
  | .testing _ => .flag false
  | .direct | .print _ => .null

def outcome (actual expected : Datum) : End :=
  if Harness.same actual expected then .success else .failed

theorem ordinary (mode : Use) (h t : World) :
    outcome (assertion mode) (assertion mode) = .success ∧ Continues h t .success := by
  refine ⟨?_,caught _ _ _⟩
  cases mode <;> rfl

end JsProof.Test262.RegExpGuarded
