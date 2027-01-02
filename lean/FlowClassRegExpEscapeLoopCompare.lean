import FlowClassRegExpEscapeFile
import FlowClassConfirmIff
import Test262RegExpEscapeLoop

/-! The same throwing-free escape assertion can be used directly, after
    a code-point iteration, or in a callback on a single UTF-16 unit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscapeLoop.LoopFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (V fire fires allocate)
open RegExpEscape (Escaped escapeRefs Env)
open RegExpEscape.EscapeFlow (normal normal_iff)
open RegExpMatch.AccessFlow (path path_effect resolves)

theorem compare_iff {x y} : compare x y = true ↔ Escaped x y := by
  refine ⟨compared,?_⟩
  intro call
  rw [compare,RegExpEscape.output,call.2.1]
  exact decide_eq_true rfl

def matchText (q : Probe) (x : Text) : Code W Unit :=
  (normal (q.input.fill x)).bind fun out => expectTrue (decide (out = q.expected.fill x))

theorem accepts_input (q x) (w : W) : Confirms w (matchText q x) (test q x) := by
  apply Confirms.of_runs
  intro t
  rw [matchText,Runs.bind_iff,test,compare_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨call,rfl⟩ := normal_iff.mp first
    obtain ⟨ok,eq⟩ := (Confirms.test ..).run.mp last
    cases of_decide_eq_true ok
    exact ⟨call,eq⟩
  rintro ⟨call,eq⟩
  exact ⟨_,_,normal_iff.mpr ⟨call,rfl⟩,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,eq⟩⟩

def whole (q : Probe) (x : Text) : Code World Unit :=
  (path escapeRefs).bind fun _ => matchText q x

theorem whole_iff {q x t} : Runs machine (whole q x) realm () t ↔
    Escaped (q.input.fill x) (q.expected.fill x) ∧ t = realm := by
  rw [whole,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨_,rfl⟩ := (path_effect ..).run.mp first
    obtain ⟨ok,eq⟩ := (accepts_input ..).run.mp last
    exact ⟨compare_iff.mp ok,eq⟩
  rintro ⟨call,eq⟩
  exact ⟨(),realm,(path_effect ..).run.mpr ⟨rfl,rfl⟩,
    (accepts_input ..).run.mpr ⟨compare_iff.mpr call,eq⟩⟩

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
