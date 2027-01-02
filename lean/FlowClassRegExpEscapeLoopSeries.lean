import FlowClassRegExpEscapeLoopPoint
import FlowClassStringCursorDrain

/-! The point loop resumes only after the preceding comparison succeeds.
    An unpaired surrogate is yielded as one code unit. -/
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

def byPoint (p : Template) (s : Text) : Code World Unit :=
  (requireRead 8 (.symbol Symbols.Constant.iterator.id) (.primitive (.text s)) (.object 12)).bind
    fun _ => Flow.StringCursor.walk (point p) (.ready s) (s.length + 1)

theorem series_iff {p xs u} :
    Runs machine (Flow.Series.compile (point p) xs) realm () u ↔
      PointChecks p xs ∧ u = realm := by
  induction xs with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨.nil,eq.symm⟩,fun h => h.2.symm⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨⟨_,_,digit,call⟩,rfl⟩ := point_iff.mp head
      obtain ⟨more,eq⟩ := ih.mp tail
      exact ⟨.cons digit call more,eq⟩
    rintro ⟨ok,eq⟩
    cases ok with | cons digit call more =>
    exact ⟨_,point_iff.mpr ⟨⟨_,_,digit,call⟩,rfl⟩,ih.mpr ⟨more,eq⟩⟩

theorem by_point {p s u} :
    Runs machine (byPoint p s) realm () u ↔ ByPoint p s ∧ u = realm := by
  have fit : (Strings.Iteration.Cursor.ready s).remaining.length < s.length + 1 :=
    Nat.lt_succ_self _
  constructor
  · intro ran
    obtain ⟨_,_,first,loop⟩ := Runs.bind_iff.mp ran
    cases (trusted (intrinsic.iterator s)).mp first
    obtain ⟨xs,drain,body⟩ := (Flow.StringCursor.walk_iff fit).mp loop
    obtain ⟨ok,eq⟩ := series_iff.mp body
    exact ⟨⟨_,drain,ok⟩,eq⟩
  rintro ⟨⟨_,drain,ok⟩,eq⟩
  exact .bind ((trusted (intrinsic.iterator s)).mpr rfl)
    ((Flow.StringCursor.walk_iff fit).mpr ⟨_,drain,series_iff.mpr ⟨ok,eq⟩⟩)

end JsProof.Test262.RegExpEscapeLoop.LoopFlow
