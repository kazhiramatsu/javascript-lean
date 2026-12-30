import Test262IntlDurationZeroOptions

/-!
TwoDigitHours is data. With it enabled the first auto check encounters a colon between minutes and seconds even if a lower-level number partition had an empty value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationZero
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open IntlDurationStyles (object)

def alternate : Styles.Slots :=
  ⟨.short,Styles.ordered.map (fun k => (k,match k with
    | .hours => ⟨.twoDigit,.auto⟩
    | .minutes | .seconds => ⟨.twoDigit,.always⟩
    | .milliseconds | .microseconds | .nanoseconds => ⟨.fractional,.auto⟩
    | _ => ⟨.short,.auto⟩)),none⟩

def minute : Piece := .number ⟨ascii "minute",.twoDigit,0,false,false,none⟩
def second : Piece := .number ⟨ascii "second",.twoDigit,0,false,true,some (0,9)⟩

theorem selected : Styles.resolve (object (options .years false)) true =
    some ⟨Intl.Options.names .duration,.ok alternate⟩ := by kernel_rfl

theorem forced : Spec.build colon alternate {} =
    ⟨.short,[[minute,.separator (ascii ":"),second]]⟩ := by kernel_rfl

theorem marked (left right : Bucket) :
    render (left ++ Render.literal (ascii ":") :: right) ≠ [] := by
  unfold render
  rw [List.flatMap_append]
  cases List.flatMap DisplayPart.value left <;> intro h <;> cases h

theorem contrast (e : Environment) :
    render (Spec.parts e (Spec.build colon alternate {})) ≠ [] := by
  rw [forced]
  change render ((write e minute ++ Render.literal (ascii ":") ::
    (write e second ++ [])) ++ []) ≠ []
  rw [List.append_nil]
  exact marked _ _

end JsProof.Test262.IntlDurationZero
