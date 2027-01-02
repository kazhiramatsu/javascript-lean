import FlowClassRegExpCharacterFields

/-! Replay each interval guard separately before the semantic program.
    The checker requires sorted interval endpoints, excludes a surrogate
    boundary within a span, and checks boundaries between adjacent spans. -/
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

open JsProof.RegExp.Property (Atom Intervals fits size)

def windows (a : Atom) : Nat → Intervals → Code Unit
  | _,[] => .done ()
  | prev,(i,j)::rest =>
    (expectTrue (decide (i ≤ j ∧ j < 0x110000))).bind fun _ =>
    (expectTrue (decide (j < 0xdc00 ∨ 0xdc00 ≤ i))).bind fun _ =>
    (expectTrue (decide (¬ Text.SurrogatePair prev i))).bind fun _ =>
    (expectTrue (a.covers i j)).bind fun _ => windows a j rest

theorem windows_effect (h a prev xs) : Confirms h (windows a prev xs) (fits a prev xs) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    cases x
    rw [windows,fits,Bool.and_assoc,Bool.and_assoc,Bool.and_assoc]
    exact (Confirms.test ..).conj ((Confirms.test ..).conj
      ((Confirms.test ..).conj ((Confirms.test ..).conj (ih _))))

def validate (p : Program) : Code Unit :=
  let xs := p.input.spans
  (expectTrue (decide (p.input.single.length ≤ 10000))).bind fun _ =>
  (expectTrue (!xs.isEmpty)).bind fun _ =>
  (expectTrue (decide (size xs ≤ 0x110000))).bind fun _ =>
    windows (required p.escape p.positive).atom 0 xs

theorem validates (p h) :
    Confirms h (validate p) (allowed p.input p.escape p.positive) := by
  rw [allowed,Block.ok,Bool.and_assoc]
  exact (Confirms.test ..).conj ((Confirms.test ..).conj
    ((Confirms.test ..).conj (windows_effect ..)))

def checked (p : Program) := (validate p).bind fun _ => program p

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (checked p) realm)
    (Flow.VM.start (.done ()) t)

theorem trace_exact {p t} : Trace p t ↔ check p = true ∧ t = fresh.2 := by
  rw [Trace,Flow.VM.execution_iff,checked,Runs.bind_iff]
  constructor
  · rintro ⟨_,h,first,next⟩
    obtain ⟨accepted,rfl⟩ := (validates ..).run.mp first
    obtain ⟨⟨_,_,_,_,_,_,size,msg,eq⟩,last⟩ := ran.mp next
    rw [eq] at msg
    exact ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨accepted,Strings.allowed_iff.mpr msg⟩,decide_eq_true size⟩,last⟩
  rintro ⟨ok,rfl⟩
  have validRanges := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  exact ⟨(),realm,(validates ..).run.mpr ⟨validRanges,rfl⟩,ran.mpr ⟨verified ok,rfl⟩⟩

theorem check_iff {p} : (∃ t, Trace p t) ↔ check p = true :=
  ⟨fun ⟨_,run⟩ => (trace_exact.mp run).1,fun ok => ⟨_,trace_exact.mpr ⟨ok,rfl⟩⟩⟩

end JsProof.Test262.RegExpCharacterClasses.EscapeFlow
