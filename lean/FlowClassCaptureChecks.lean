import FlowClassCaptureCells

/-! Read length before each index walk, then re-resolve the result and
    subject names before checking the two metadata fields. -/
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

def sizes (pair : RegExpArray.Pair) (n : Nat) : Code Unit :=
  ((expectTrue (decide (n ≤ Arrays.maxLength))).bind fun _ =>
    sample pair.expected Assign.lengthKey (.number (.ofNat n))).bind fun _ =>
      compareAt pair Assign.lengthKey

theorem sizes_effect (pair n h) :
    Confirms h (sizes pair n) (lengths h pair n) :=
  ((Confirms.test _ _).conj (sample_effect ..)).conj (compare_effect ..)

def array (p : Program) (i j : ObjectId) : Code Unit :=
  (sizes ⟨i,j⟩ p.entries.length).bind fun _ => loopAt ⟨i,j⟩ 0 p.entries.length

theorem array_effect (p i j h) : Confirms h (array p i j)
    (lengths h ⟨i,j⟩ p.entries.length && RegExpArray.loop h ⟨i,j⟩ 0 p.entries.length) :=
  (sizes_effect ..).conj (loop_effect ..)

def fields (p : Program) (i : ObjectId) : Code Unit :=
  ((path [result p i,input p]).bind fun _ =>
    sample i indexKey (.number (.ofNat p.index))).bind fun _ =>
      sample i inputKey (.text p.subject)

theorem fields_effect (p i h) : Confirms h (fields p i)
    (RegExpMatch.resolve h [result p i,input p] &&
      RegExpExecArguments.read h i indexKey (.number (.ofNat p.index)) &&
      RegExpExecArguments.read h i inputKey (.text p.subject)) :=
  ((path_effect ..).conj (sample_effect ..)).conj (sample_effect ..)

end JsProof.Test262.RegExpCaptureReset.ResetFlow
