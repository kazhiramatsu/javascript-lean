import FlowClassRegExpEscapeLoopSplit
import FlowClassRegExpEscapeLoopEach

/-! Produce the array before looking up forEach and allocating its arrow. -/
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
open Objects.ArrayCallback

def reserve (xs : List V) : Code World Unit :=
  (allocate (array xs)).bind fun i =>
    (requireRead i (PrimitiveHome.key "forEach") (.object i) (.object 15)).bind fun _ =>
      (allocate (proto 1)).bind fun _ => .done ()

theorem reserved {xs : List V} {t} (fits : xs.length ≤ Arrays.maxLength) :
    Runs machine (reserve xs) realm () t ↔ t = running xs := by
  rw [reserve,Flow.Linear.joined]
  constructor
  · rintro ⟨_,_,fresh,rest⟩
    cases fresh
    obtain ⟨_,_,seen,tail⟩ := Runs.bind_iff.mp rest
    cases (trusted (layout fits).inherited).mp seen
    obtain ⟨_,_,arrow,done⟩ := Flow.Linear.joined.mp tail
    cases arrow
    cases done
    rfl
  rintro rfl
  exact ⟨16,allocated xs,rfl,.bind ((trusted (layout fits).inherited).mpr rfl)
    (Flow.Linear.joined.mpr ⟨17,running xs,rfl,.done⟩)⟩

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
