import FlowClassRegExpEscapeLoopSeries
import FlowClassStringSplitFields

/-! Split visits code units, including lone surrogate halves. The split
    limit itself implies the maximum array length bound for the callback. -/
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

open Strings.Splitting (limit)
open PrimitiveHome (key)

def split (s : Text) : Code World (List Text) :=
  (requireRead 8 (key "split") (.primitive (.text s)) (.object 11)).bind fun _ =>
    (requireRead 8 (.symbol Symbols.Constant.split.id)
      (.primitive (.text [])) .undef).bind fun _ =>
        Flow.SplitFields.plain s (some []) (limit none)

theorem split_iff {s xs t} : Runs machine (split s) realm xs t ↔
    Strings.Splitting.Split s (some []) (limit none) xs ∧ t = realm := by
  rw [split,Runs.bind_iff,← Strings.Splitting.split_iff]
  constructor
  · rintro ⟨_,_,first,more⟩
    cases (trusted (intrinsic.split s)).mp first
    obtain ⟨_,_,hook,last⟩ := Runs.bind_iff.mp more
    cases (trusted intrinsic.noHook).mp hook
    rw [Flow.Linear.runs_iff,Flow.SplitFields.plain_effect] at last
    cases last
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,(trusted (intrinsic.split s)).mpr rfl,
    .bind ((trusted intrinsic.noHook).mpr rfl)
      (Flow.Linear.runs_iff.mpr (Flow.SplitFields.plain_effect ..))⟩

theorem length_bound (cut : Strings.Splitting.Split s (some []) (limit none) xs) :
    (entries xs).length ≤ Arrays.maxLength := by
  rw [entries,List.length_map,← Strings.Splitting.split_iff.mpr cut,Strings.Splitting.split,
    List.length_map]
  exact List.length_take_le _ _

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
