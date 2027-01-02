import FlowClassRegExpEscapeFile
import FlowClassStringCreationInvoke
import Test262RegExpEscapeType

/-! Evaluate actual arguments before entering RegExp.escape. A boxed
    String takes the ordinary constructor path including prototype lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeType.TypeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V object allocate fire fires)
open RegExpMatch.AccessFlow (path path_effect resolves checked check_effect)
open RegExpEscape (escapeRefs errorRef)
open Flow.UnicodeSchedule (createString creation_iff)
open StringCalls.ArgumentFlow (methods models)

def input : Argument → Code V
  | .scalar d => .done (.primitive d)
  | .object => object (proto 0)
  | .array => fetch (Arrays.literal (some 10) []) object
  | .wrapper s => (RegExpMatch.AccessFlow.check stringRef).bind fun _ =>
      (createString fire methods create true (.supplied (.primitive (.text s)) none)).bind fun
      | .normal v => .done v
      | _ => .blocked "String constructor failed"

theorem fresh_iff {h o v t} : Runs machine (object o) h v t ↔ Fresh h o v t := by
  rw [Flow.Linear.runs_iff]
  constructor
  · intro hit
    cases hit
    exact allocated h o
  rintro ⟨i,eq,_,_,rfl⟩
  cases eq
  rfl

theorem prepared_iff {a h v t} : Runs machine (input a) h v t ↔ Prepared h a v t := by
  constructor
  · intro hit
    cases a with
    | scalar => cases hit; exact .scalar
    | object => exact .object (fresh_iff.mp hit)
    | array => exact .array rfl (fresh_iff.mp hit)
    | wrapper =>
      obtain ⟨_,_,read,next⟩ := Runs.bind_iff.mp hit
      obtain ⟨found,rfl⟩ := (check_effect ..).run.mp read
      obtain ⟨c,_,made,done⟩ := Runs.bind_iff.mp next
      cases c <;> cases done
      exact .wrapper (checked.mp found) ((creation_iff (r := create) fires models).mp made)
  intro cert
  cases cert with
  | scalar => exact .done
  | object made => exact fresh_iff.mpr made
  | array arr made => cases arr; exact fresh_iff.mpr made
  | wrapper read call =>
    exact .bind ((check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩)
      (.bind ((creation_iff (r := create) fires models).mpr call) .done)

end JsProof.Test262.RegExpEscapeType.TypeFlow
