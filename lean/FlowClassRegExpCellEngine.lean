import FlowClassRegExpSetFiles
import Test262RegExpCell

/-! A matcher is selected from the receiver's actual compiled rule. Both an
    inline literal and a binding can be queried with either engine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCell.CellFlow
open Objects
open Values (Text)
open StringScripts (World)
open StringScripts.StringFlow (fire fires Code)
open StringFlags (Scope Realm)
open RegExpSetSite (Language Literal createRx)
open RegExpSetSite.SiteFlow (Engine Models codePoint codePoint_models evaluate evaluate_iff
  observed_iff createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpCursor.CursorFlow (methods models)
open RegExpCursor (Method)
open RegExpSteps (ops)
open Flow (Runs)
open Flow.Linear (machine sequence effect effect_of_implements Cell fetch)
variable {α : Type} {m : Language α} {exe : Engine α}

def engine : Engine Rule
  | .points p => codePoint p
  | .units p => Flow.PatternActions.localFlags methods ops p

theorem supports : Models engine language := by
  intro p i s
  cases p with
  | points p => exact codePoint_models p i s
  | units p => exact Flow.PatternActions.local_iff models p i s

def expectMiss (exe : Engine α) (p : α) (i : ObjectId) (s : Text) : Code Unit :=
  (RegExpMatch.AccessFlow.check (Method.exec.lookup i)).bind fun _ =>
    (Flow.PatternActions.text methods.conversion ops.strings (.primitive (.text s))).bind fun
    | .normal input => (exe p i input).bind fun
      | .normal none => .done ()
      | _ => .blocked "expected null from exec"
    | _ => .blocked "abrupt conversion"

theorem miss_iff (ok : Models exe m) {p i s h t} :
    Runs machine (expectMiss exe p i s) h () t ↔ Missed m p i s h t := by
  rw [expectMiss,Runs.bind_iff]
  have string : Flow.Effect.Implements machine
      (Flow.PatternActions.text methods.conversion ops.strings (.primitive (.text s)))
      (fun h => Strings.toText ops.strings h (.primitive (.text s))) := Flow.PatternActions.text_iff (ops := ops.strings) models.conversion
    (.primitive (.text s))
  constructor
  · rintro ⟨_,_,first,more⟩
    obtain ⟨member,rfl⟩ := (check_effect ..).run.mp first
    obtain ⟨ans,u,converted,attempt⟩ := Runs.bind_iff.mp more
    cases ans with
    | normal a =>
      obtain ⟨(_|_)|_|_,_,hit,done⟩ := Runs.bind_iff.mp attempt
      all_goals cases done
      exact ⟨checked.mp member,_,_,Strings.coerce_iff.mp (string.mp converted),
        m.checked.mp ((ok ..).mp hit)⟩
    | _ => cases attempt
  rintro ⟨member,a,u,converted,hit⟩
  exact ⟨_,_,(check_effect ..).run.mpr ⟨checked.mpr member,rfl⟩,
    .bind (string.mpr (Strings.coerce_iff.mpr converted)) (.bind ((ok ..).mpr (m.checked.mpr hit)) .done)⟩

end JsProof.Test262.RegExpCell.CellFlow
