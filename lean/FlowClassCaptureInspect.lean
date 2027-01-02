import FlowClassCaptureChecks

/-! Publish the match before allocating the comparison array. Both arrays
    are read from the resulting heap, with no intervening restore. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCaptureReset.ResetFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine Confirms expectTrue)
open Flow.Linear.Commands (receipt)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires allocate)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (path path_effect check_effect)
open RegExpUnit (indexKey inputKey)
open RegExpArray.ArrayFlow (sample sample_effect compareAt compare_effect loopAt loop_effect)

def reference (p : Program) : Code ObjectId :=
  fetch (Arrays.literal (some 1) (entries p)) fun o => allocate o

theorem reference_effect (p h) :
    effect (reference p) h = expect p h := by
  rw [reference,expect]
  apply Flow.Linear.Query.Reads.visit
  intro o
  rfl

def verify (p : Program) (i : ObjectId) : Code Unit :=
  (place p.result (.object i)).bind fun _ =>
    (RegExpMatch.AccessFlow.check (result p i)).bind fun _ =>
      (reference p).bind fun j =>
        (array p i j).bind fun _ => fields p i

theorem verify_effect (p i h) :
    effect (verify p i) h = (inspect p i h).map receipt := by
  rw [verify,inspect]
  apply Flow.Linear.Framed.then_heap (place_effect ..)
  intro t
  rw [(check_effect ..).thenDo]
  cases (result p i).check t
  · rfl
  dsimp only [ite_true]
  apply Flow.Linear.Gate.value (reference_effect p t)
  intro j u
  rw [(array_effect ..).thenDo]
  cases lengths u ⟨i,j⟩ p.entries.length && RegExpArray.loop u ⟨i,j⟩ 0 p.entries.length
  · rfl
  dsimp only [ite_true]
  rw [fields_effect]
  cases RegExpMatch.resolve u [result p i,input p] &&
    RegExpExecArguments.read u i indexKey (.number (.ofNat p.index)) &&
    RegExpExecArguments.read u i inputKey (.text p.subject) <;> rfl

end JsProof.Test262.RegExpCaptureReset.ResetFlow
