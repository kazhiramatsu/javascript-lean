import FlowClassRegExpEscapeLoopRealm

/-! ByUnit fixes the callback layout and every invoked escape. The final
    heap also contains the split array and the fresh arrow. -/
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

def byUnit (q : Probe) (s : Text) : Code World Unit :=
  (split s).bind fun parts =>
    (reserve (entries parts)).bind fun _ => execute q (entries parts)

theorem by_unit {q s t} : Runs machine (byUnit q s) realm () t ↔
    ByUnit q s ∧ t = running (entries (pieces s)) := by
  rw [byUnit,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,cut,rest⟩
    obtain ⟨fields,rfl⟩ := split_iff.mp cut
    have fit := length_bound fields
    obtain ⟨_,_,made,eachRow⟩ := Runs.bind_iff.mp rest
    cases (reserved fit).mp made
    obtain ⟨seen,eq⟩ := (executed fit).mp eachRow
    exact ⟨⟨_,fields,layout fit,verified_fields fit seen,seen⟩,
      by rw [eq,pieces,Strings.Splitting.split_iff.mpr fields]⟩
  rintro ⟨⟨_,fields,_,_,seen⟩,eq⟩
  have fit := length_bound fields
  rw [pieces,Strings.Splitting.split_iff.mpr fields] at eq
  exact ⟨_,_,split_iff.mpr ⟨fields,rfl⟩,
    .bind ((reserved fit).mpr rfl) ((executed fit).mpr ⟨seen,eq⟩)⟩

theorem invoked {q s t} (run : Runs machine (byUnit q s) realm () t)
    (field : x ∈ pieces s) : Runs machine (whole q x) t () t := by
  obtain ⟨⟨_,fields,made,checks,tr⟩,rfl⟩ := by_unit.mp run
  rw [pieces,Strings.Splitting.split_iff.mpr fields] at field ⊢
  refine .bind ((path_effect ..).run.mpr ⟨resolves.mpr made.resolves,rfl⟩) ?_
  apply (accepts_input ..).run.mpr
  refine ⟨compare_iff.mpr ?_,rfl⟩
  clear fields made tr
  generalize running _ = h at checks
  induction checks with
  | nil => cases field
  | cons escaped _ _ ih =>
    cases field with
    | head => exact escaped
    | tail _ rest => exact ih rest

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
