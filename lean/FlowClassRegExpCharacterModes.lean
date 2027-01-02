import FlowClassRegExpCharacterBuild
import FlowClassStringPatternTable
import Test262RegExpCharacterClasses

/-! Check each test call on the constructed string in declaration order.
    The successful branch never enters the diagnostic loop, so no entry
    is appended to the existing error array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCharacterClasses.EscapeFlow
open Objects EscapedClasses
open Values (Text)
open RegExpFold (Alphabet)
open JsProof.RegExp.Property (Block text Succeeds)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPatternValues (Table)
open StringPatternValues.ValueFlow (table table_iff)

def call (p : Program) (s : Text) (m : Alphabet) : Code Unit :=
  Flow.EscapeMatcher.expect m p.escape p.positive s p.positive

def tests (p : Program) (s : Text) (alphabet : List Alphabet) :=
  Flow.Series.compile (call p s) alphabet

theorem quiet_iff {p ms h t} :
    Runs machine (tests p (subject p) ms) h () t ↔ Quiet p h ms t := by
  induction ms with
  | nil =>
    rw [tests,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all;rfl⟩
  | cons m ms ih =>
    rw [tests,Flow.Series.cons]
    constructor
    · rintro ⟨_,ran,tail⟩
      obtain ⟨answer,rfl⟩ := Flow.EscapeMatcher.expect_iff.mp ran
      exact .step answer (ih.mp tail)
    intro all
    cases all with
    | step first rest =>
      exact ⟨h,Flow.EscapeMatcher.expect_iff.mpr ⟨first,rfl⟩,ih.mpr rest⟩

theorem each_mode {p h} (all : Quiet p h modes h) (m : Alphabet) :
    Matched m p.escape p.positive (subject p) ↔ p.positive = true := by
  cases all with
  | step units tail =>
    cases tail with
    | step unicode tail =>
      cases tail with
      | step sets _ =>
        cases m with
        | units => exact units
        | unicode => exact unicode
        | sets => exact sets

def buildPlan (p : Program) : Code Text :=
  (expectTrue (decide (p.input.single.length ≤ 10000))).bind fun _ =>
    JsProof.RegExp.Property.FlowMatch.build (required p.escape p.positive).atom p.input

theorem build_iff {p h s t} :
    Runs machine (buildPlan p) h s t ↔
      p.input.single.length ≤ 10000 ∧ Succeeds (required p.escape p.positive).atom p.input ∧
      s = subject p ∧ t = h := by
  rw [buildPlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,mid,limit,run⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp limit
    exact ⟨of_decide_eq_true yes,JsProof.RegExp.Property.FlowMatch.build_iff.mp run⟩
  rintro ⟨yes,rest⟩
  exact ⟨(),h,(Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩,
    JsProof.RegExp.Property.FlowMatch.build_iff.mpr rest⟩

def begin (p : Program) : Code Table :=
  (buildPlan p).bind fun s =>
  (table []).bind fun a =>
  (tests p s modes).bind fun _ => .done a

theorem began {p a t} : Runs machine (begin p) realm a t ↔
    Validated p.input p.escape p.positive ∧
    StringPatternValues.literal realm [] = some (a,t) ∧ Quiet p t modes t := by
  rw [begin,Runs.bind_iff]
  constructor
  · rintro ⟨s,h,hit,next⟩
    obtain ⟨lone,ok,rfl,rfl⟩ := build_iff.mp hit
    obtain ⟨_,u,alloc,rest⟩ := Runs.bind_iff.mp next
    obtain ⟨_,_,ran,done⟩ := Runs.bind_iff.mp rest
    cases done
    have quiet := quiet_iff.mp ran
    cases unchanged quiet
    refine ⟨⟨lone,ok,each_mode quiet,?_⟩,table_iff.mp alloc,quiet⟩
    intro chunks eq m
    rw [JsProof.RegExp.Property.chunked,eq]
    exact each_mode quiet m
  rintro ⟨ok,made,quiet⟩
  exact ⟨subject p,realm,build_iff.mpr ⟨ok.lone,ok.helper,rfl,rfl⟩,
    .bind (table_iff.mpr made) (.bind (quiet_iff.mpr quiet) .done)⟩

end JsProof.Test262.RegExpCharacterClasses.EscapeFlow
