import FlowClassRegExpUnicodeLibrary

/-! The dynamic exec guard follows from the current literal and
    the concrete cursor operations. In the global branch the array
    comes from the collection step instead. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)
open RegExpItems (driver input start initial path)
open RegExpItems.ItemFlow (table table_valid Native native existsAt exists_effect present
  goals goals_iff goals_effect prepared_iff)
open RegExpUnicode (library)

theorem intrinsic {c p h j t} (ready : Native c p.source.flags h)
    (ran : Runs machine (invoke c p) h (.normal (.object j)) t) :
    RegExpUnicode.array (driver c p.source.flags) h c.id (input p) =
      some (.normal (.object j),t) := by
  let d := driver c p.source.flags
  let lib := library d
  have yes := Objects.RegExpMatches.run_iff.mpr (invoked.mp ran)
  have asText (s : Text) :
      Strings.toText lib.exec.strings h (.primitive (.text s)) =
        if Strings.allowed s then some (.normal s,h) else none := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun r => (r,h)) = _
    cases Strings.allowed s <;> rfl
  obtain ⟨f,read⟩ := ready.1
  have flags : RegExpFlags.access lib.exec.getter lib.flagsGetter lib.exec.fuel h c.id
    Strings.Protocol.flags = some (.normal (.primitive (.text f)),h) := read
  have ordinaryAt : RegExpUnicode.ordinary d c.id h = true := ordinary ready
  change Objects.RegExpMatches.run lib h (.object c.id) (input p) = _ at yes
  change RegExpUnicode.array d h c.id (input p) = _
  rw [Objects.RegExpMatches.run,input,asText] at yes
  rw [RegExpUnicode.array,input,asText]
  cases valid : Strings.allowed p.subject
  · rw [valid] at yes; cases yes
  rw [valid] at yes
  change Objects.RegExpMatches.flags lib c.id p.subject h = _ at yes
  rw [Objects.RegExpMatches.flags] at yes
  erw [flags] at yes
  rw [ite_eq_left rfl]
  dsimp only [Outcome.after,Outcome.bind,Option.bind_eq_bind,Option.bind_some] at yes ⊢
  rw [asText] at yes
  erw [flags]
  dsimp only [Outcome.bind,Option.bind_some]
  rw [asText]
  cases validFlags : Strings.allowed f
  · rw [validFlags] at yes; cases yes
  rw [validFlags] at yes
  change RegExpUnicode.probe d c.id p.subject f h = _
  rw [RegExpUnicode.probe,ordinaryAt,Bool.or_true]
  exact yes

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
