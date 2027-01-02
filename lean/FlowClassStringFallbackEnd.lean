import FlowClassStringFallbackSecond

/-! Consume the actual fallback result exactly once. The primitive
    codec and case transform do not perform another method call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseFallback.FallbackFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter proto lookup)
open StringScripts.StringFlow (Code OutcomeCode V get get_effect)
open StringUnitLoop (Measured Iterations Checked)
open StringCaseLegacy.CaseFlow (target domain)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff)
open StringSplitOrder (Methods Body ops find invoke)
open StringSplitOrder.OrderFlow (body body_effect source source_iff)
open StringFallbackOrder (Fallback)
open Strings.Entrance (Failure)
variable {i : ObjectId} {ms : Methods} {h t : World}

open Objects.Strings
open Flow.UnicodeSchedule (finish finish_effect)
open Flow.PatternActions (codec codec_iff)

def cast (ms : Methods) : Exit → OutcomeCode Text
  | .normal v => codec (ops ms).codec.asText v
  | .throwValue e => .done (.throwValue e)
  | .typeError => .done .typeError

theorem cast_effect {r} (ok : Fallback ms h i (r,t)) :
    effect (cast ms r) t = Strings.toText (ops ms) h (.object i) := by
  rw [Strings.toText,Strings.coerce,Conversion.Exotic.run_iff.mpr ok.converts]
  cases r with
  | normal x =>
    rw [cast,Flow.Linear.effect_of_implements (codec_iff ..)]
    rfl
  | _ => rfl

theorem cast_state {r a z} (done : Runs machine (cast ms r) t a z) : z = t := by
  cases r with
  | normal v =>
    obtain ⟨_,_,eq⟩ := Assign.map_some ((codec_iff ..).mp done)
    cases eq
    rfl
  | _ => cases done; rfl

def continueCase (mode : Bool) (d : Casing.Direction) :
    Objects.Completion Text → Code (Except Entrance.Failure Text)
  | .normal s => Flow.UnicodeSchedule.finish (domain mode) d s none
  | .typeError => .done (.error .typeError)
  | .throwValue e => .done (.error (.thrown e))

def after (ms : Methods) (mode : Bool) (d : Casing.Direction) (r : Exit) :=
  (cast ms r).bind (continueCase mode d)

theorem after_effect {r} (ok : Fallback ms h i (r,t)) (mode d) :
    effect (after ms mode d r) t =
      LocaleCase.run (domain mode) d (ops ms) h (.object i) := by
  rw [after,sequence,cast_effect ok,LocaleCase.run,Entrance.execute,Entrance.run]
  cases Strings.toText (ops ms) h (.object i) with
  | none => rfl
  | some pair =>
    obtain ⟨out,z⟩ := pair
    cases out with
    | normal s => exact finish_effect (domain mode) d s none z
    | _ => rfl

theorem after_state {mode d r a z} (done : Runs machine (after ms mode d r) t a z) :
    z = t := by
  obtain ⟨out,u,first,rest⟩ := Runs.bind_iff.mp done
  obtain rfl := cast_state first
  cases out with
  | normal s =>
    rw [continueCase,Flow.Linear.runs_iff,finish_effect,LocaleCase.finish] at rest
    cases enabled : domain mode d s <;> rw [enabled] at rest
    · cases rest
    rw [ite_eq_left rfl,Casing.finish] at rest
    dsimp only at rest
    split at rest <;> cases rest
    rfl
  | _ => cases rest; rfl

end JsProof.Test262.StringCaseFallback.FallbackFlow
