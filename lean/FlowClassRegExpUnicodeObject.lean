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

/-- A primitive text conversion never changes the heap. If it is
    supported, only the single continuation at the input pair matters. -/
theorem text_continuation {S A : Type} {ops : Strings.Ops S} {h : Heap S} {s : Text}
    {k l : Text → Heap S → Option (Outcome S A)} (same : k s h = l s h) :
    Outcome.after (Strings.toText ops h (.primitive (.text s))) k =
      Outcome.after (Strings.toText ops h (.primitive (.text s))) l := by
  have value : Strings.toText ops h (.primitive (.text s)) =
      if Strings.allowed s then some (.normal s,h) else none := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun r => (r,h)) = _
    cases Strings.allowed s <;> rfl
  rw [value]
  cases Strings.allowed s with
  | false => rfl
  | true => exact same

/-- For any driver whose flags access is an effect-free text read
    and whose dynamic exec path is intrinsic, the guarded and standard
    programs have identical outcomes, including abrupt completions. -/
theorem intrinsic_array {S : Type} {d : RegExpArrayResult.Driver S} {h : Heap S}
    {i : ObjectId} {f : Text} (s : Text)
    (read : RegExpFlags.access d.ops.exec.getter d.flagsGetter
      d.ops.exec.fuel h i Strings.Protocol.flags =
        some (.normal (.primitive (.text f)),h))
    (native : RegExpUnicode.ordinary d i h = true) :
    RegExpUnicode.array d h i (.primitive (.text s)) =
      Objects.RegExpMatches.run (library d) h (.object i) (.primitive (.text s)) := by
  rw [RegExpUnicode.array,Objects.RegExpMatches.run]
  apply text_continuation
  rw [Objects.RegExpMatches.flags]
  have getFlags : (library d).flagsGetter = d.flagsGetter := rfl
  -- Project to native first. Comparing the two dispatch records by
  -- reduction also unfolds both regex engines, including their matchers.
  have get : (library d).exec.getter = d.ops.exec.getter :=
    Eq.trans (b := d.native.getter) rfl rfl
  have fuel : (library d).exec.fuel = d.ops.exec.fuel :=
    Eq.trans (b := d.native.fuel) rfl rfl
  rw [getFlags,get,fuel,read]
  change Outcome.after (Strings.toText (library d).exec.strings h (.primitive (.text f)))
      (RegExpUnicode.probe d i s) =
    Outcome.after (Strings.toText (library d).exec.strings h (.primitive (.text f)))
      (Objects.RegExpMatches.choose (library d) i s)
  apply text_continuation
  rw [RegExpUnicode.probe,native,Bool.or_true,ite_eq_left rfl]

theorem intrinsic_result {S : Type} {d : RegExpArrayResult.Driver S} {h : Heap S}
    {i : ObjectId} {s : Text} {out : Outcome S Objects.Value}
    (read : ∃ f, RegExpFlags.access d.ops.exec.getter d.flagsGetter
        d.ops.exec.fuel h i Strings.Protocol.flags =
          some (.normal (.primitive (.text f)),h))
    (native : RegExpUnicode.ordinary d i h = true)
    (ok : Objects.RegExpMatches.Executed (library d) h (.object i) (.primitive (.text s)) out) :
    RegExpUnicode.array d h i (.primitive (.text s)) = some out := by
  obtain ⟨_,hit⟩ := read
  exact (intrinsic_array s hit native).trans (Objects.RegExpMatches.run_iff.mpr ok)

theorem intrinsic {c p h j t} (ready : Native c p.source.flags h)
    (ran : Runs machine (invoke c p) h (.normal (.object j)) t) :
    RegExpUnicode.array (driver c p.source.flags) h c.id (input p) =
      some (.normal (.object j),t) :=
  intrinsic_result (d := driver c p.source.flags) (s := p.subject)
    ready.1 (ordinary ready) (invoked.mp ran)

end JsProof.Test262.RegExpUnicodeMatch.MatcherFlow
