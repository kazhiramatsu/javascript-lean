import FlowClassRegExpDirectionEngine
import FlowClassStringPatternReplay

/-! Exec reads the method before converting the argument and exposes the
    actual array identity. String.match instead selects its method before
    allocating the pattern and invoking the symbol protocol. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectional.DirectionFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence fetch expectTrue Confirms machine)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire)
open RegExpDirections (Rule)
open RegExpTemplate (text)

open Flow.PatternActions (directional_iff)
open RegExpMatch.AccessFlow (check_effect checked)
open StringPattern.PatternFlow (select selected_iff lookup_exact)

def create (p : Literal) : Code Frame :=
  .read fun h =>
    let (i,t) := h.allocate StringFlags.literal
    .write t (.done ⟨i,p.flags⟩)

theorem create_iff {p h x t} :
    Runs machine (create p) h x t ↔ Allocated p h x t := by
  rw [Flow.Linear.runs_iff]
  change (some (allocate p h) = some (x,t)) ↔ _
  rw [Option.some.injEq]
  refine ⟨fun yes => ?_,fun ok => ok.1⟩
  have ok := allocated p h
  rw [yes] at ok
  exact ok

def exec (x : Frame) (p : Rule) (s : Text) : Code V :=
  (RegExpMatch.AccessFlow.check (execRead x.id)).bind fun _ =>
    (require (Flow.PatternActions.text (base x).conversion (native x).strings (text s))).bind
      fun z => (require (Flow.PatternActions.find (base x) (native x) p x.id z)).bind
        fun r => .done (RegExpUnit.external r)

theorem exec_iff {x p s h v t} : Runs machine (exec x p s) h v t ↔ Direct x p s h v t := by
  rw [exec,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,read,next⟩
    obtain ⟨found,rfl⟩ := (check_effect ..).run.mp read
    obtain ⟨z,w,converted,next⟩ := Runs.bind_iff.mp next
    obtain ⟨r,y,ran,done⟩ := Runs.bind_iff.mp next
    cases done
    exact ⟨checked.mp found,z,w,r,
      (Flow.PatternActions.coerced (ops := (native x).strings)
        (base_models x).conversion).mp (require_iff.mp converted),
      (directional_iff (base_models x)).mp (require_iff.mp ran),rfl⟩
  rintro ⟨read,z,w,r,converted,ran,rfl⟩
  exact ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩,
    .bind (require_iff.mpr ((Flow.PatternActions.coerced (ops := (native x).strings)
      (base_models x).conversion).mpr converted))
      (.bind (require_iff.mpr ((directional_iff (base_models x)).mpr ran)) .done)⟩

def send (p : Literal) (s : Text) : Method → Code V
  | .exec => (create p).bind fun x => exec x p.rule s
  | .matching => (select .matching (text s)).bind fun _ =>
      (create p).bind fun x => (require (matching x p.rule s)).bind fun result =>
        fetch result .done

theorem send_iff {p s m h v t} : Runs machine (send p s m) h v t ↔ Called p s h m v t := by
  constructor
  · intro ran
    cases m with
    | exec =>
      obtain ⟨x,w,first,next⟩ := Runs.bind_iff.mp ran
      exact .exec (create_iff.mp first) (exec_iff.mp next)
    | matching =>
      obtain ⟨_,u,read,next⟩ := Runs.bind_iff.mp ran
      obtain ⟨x,w,first,next⟩ := Runs.bind_iff.mp next
      obtain ⟨_|result,y,hit,done⟩ := Runs.bind_iff.mp next <;> cases done
      exact .matching (selected_iff.mp read) (create_iff.mp first)
        (matching_iff.mp (require_iff.mp hit))
  intro ok
  cases ok with
  | exec made ran => exact .bind (create_iff.mpr made) (exec_iff.mpr ran)
  | matching read made ran =>
    exact .bind (selected_iff.mpr read) (.bind (create_iff.mpr made)
      (.bind (require_iff.mpr (matching_iff.mpr ran)) .done))

end JsProof.Test262.RegExpDirectional.DirectionFlow
