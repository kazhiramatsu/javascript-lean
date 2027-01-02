import FlowClassStringPatternReplay
import Test262StringPatternPair

/-! The subject may be a string expression or a method-bearing
    object converted and optionally boxed. For the second path the
    object's construction precedes the String binding lookup. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (World operations)
open StringScripts.StringFlow (Code V basic basic_effect body body_effect operand operand_effect)
open StringPattern (initial)
open StringPattern.PatternFlow (receiver receiver_iff convert convert_iff)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open Values (Text Datum)

def finishPlan (s : Text) : Bool → Code V
  | false => .done (.primitive (.text s))
  | true => (path StringPattern.constructor).bind fun _ => basic (.boxed (.datum (.text s)))

theorem finish_iff {h s b v t} :
    Flow.Runs machine (finishPlan s b) h v t ↔ Finished h s b v t := by
  constructor
  · intro reached
    cases b with
    | false => cases reached; exact .primitive
    | true =>
      obtain ⟨_,_,head,act⟩ := Flow.Runs.bind_iff.mp reached
      obtain ⟨got,rfl⟩ := (path_effect ..).run.mp head
      rw [Flow.Linear.runs_iff,basic_effect] at act
      exact .wrapped (resolves.mp got) act
  intro ok
  cases ok with
  | primitive => exact .done
  | wrapped found act =>
    exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩)
      (Flow.Linear.runs_iff.mpr ((basic_effect ..).trans act))

def base : Input → Code V
  | .text s mode => receiver s mode
  | .object m boxed =>
    (operand m.object).bind fun x =>
      (path [StringPattern.stringBinding]).bind fun _ =>
        (convert x).bind fun s => finishPlan s boxed

theorem base_iff {a v t} : Flow.Runs machine (base a) initial v t ↔ Received a v t := by
  constructor
  · intro ran
    cases a with
    | text => exact .literal (receiver_iff.mp ran)
    | object =>
      obtain ⟨_,_,made,rest⟩ := Flow.Linear.joined.mp ran
      rw [operand_effect] at made
      obtain ⟨_,_,head,next⟩ := Flow.Runs.bind_iff.mp rest
      obtain ⟨got,rfl⟩ := (path_effect ..).run.mp head
      obtain ⟨_,_,text,wrapped⟩ := Flow.Runs.bind_iff.mp next
      exact .conversion made (resolves.mp got) (convert_iff.mp text) (finish_iff.mp wrapped)
  intro ok
  cases ok with
  | literal got => exact receiver_iff.mpr got
  | conversion made found text wrapped =>
    exact .bind (Flow.Linear.runs_iff.mpr ((operand_effect ..).trans made))
      (.bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩)
        (.bind (convert_iff.mpr text) (finish_iff.mpr wrapped)))

def admitted : Input → Bool
  | .text s _ => StringPattern.charRange s && s.length ≤ 192
  | .object .. => true

def checkedBase (a : Input) : Code V :=
  (expectTrue (admitted a)).bind fun _ => base a

theorem checked_iff_input {a v t} :
    Flow.Runs machine (checkedBase a) initial v t ↔ Received a v t ∧ admitted a = true := by
  rw [checkedBase,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,confirm,rest⟩
    obtain ⟨pass,rfl⟩ := (Confirms.test ..).run.mp confirm
    exact ⟨base_iff.mp rest,pass⟩
  rintro ⟨got,ok⟩
  exact ⟨(),_,(Confirms.test ..).run.mpr ⟨ok,rfl⟩,base_iff.mpr got⟩

end JsProof.Test262.StringPatternPair.PairFlow
