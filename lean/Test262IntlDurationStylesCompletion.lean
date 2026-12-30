import Test262IntlDurationStylesConflict
import Test262CompletionsValue

/-!
The non-empty for-of bodies have value-bearing expression statements. The final assignment returns the written string, even though the last test assertion returned undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Completions (undefined)
open Intl.Options (ascii)

def Command.completion : Command → Completions.Completion
  | .put _ f => Completions.returned (.text (ascii f.name))
  | .assertThrows _ => undefined

def evaluated (prior : Completions.Completion) : List Command → Completions.Completion
  | [] => prior
  | x::xs => evaluated (Completions.append prior x.completion) xs

def Finished (cs : List Command) (v : Completions.Scalar) : Prop :=
  ∀ prior : Completions.Completion, prior.kind = .normal → evaluated prior cs = Completions.returned v

theorem follow {prior : Completions.Completion} (normal : prior.kind = .normal) (c : Command)
    (rest : List Command) :
    evaluated prior (c::rest) = evaluated c.completion rest := by
  rw [evaluated,Completions.append,ite_eq_left normal]
  cases c <;> rfl

theorem completion : Finished commands (.text (ascii "2-digit")) := by
  intro prior normal
  change evaluated prior (.put .hours .numeric :: commands.tail) = _
  rw [follow normal]
  rfl

end JsProof.Test262.IntlDurationStyles
