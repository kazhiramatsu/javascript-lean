import FlowClassRegExpUnicodeChoices

/-! A true helper result short-circuits the conjunction. Its
    negation is the decision whether to call the constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

def probe (s : Text) : Test → Code Bool
  | .choices xs => choices s xs
  | .ranges xs => interval s xs
  | .equal x => .done (decide (s = x))

theorem probe_effect (s : Text) (x : Test) (h : World) :
    effect (probe s x) h = some (test s x,h) := by
  cases x with
  | choices => exact choices_effect ..
  | ranges => exact interval_effect ..
  | equal => rfl

theorem test_eq {x b} (ok : Returns s x b) : test s x = b := by
  cases ok with
  | equal => rfl
  | choices hit => exact first_eq hit
  | ranges hit => exact ranges_eq hit

def screen (s : Text) : List Test → Code Bool
  | [] => .done true
  | x :: xs => (probe s x).bind fun hit =>
    if hit then .done false else screen s xs

theorem screen_effect (s : Text) (xs : List Test) (h : World) :
    effect (screen s xs) h = some (enter s xs,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [screen,sequence,probe_effect,enter]
    cases test s x
    · exact ih
    · rfl

theorem enter_eq {xs b} (ok : Guard s xs b) : enter s xs = b := by
  induction ok with
  | done => rfl
  | skip hit => rw [enter,test_eq hit];rfl
  | next miss _ ih => rw [enter,test_eq miss]; exact ih

theorem screen_iff {xs b} :
    Runs machine (screen s xs) h b t ↔ Guard s xs b ∧ t = h := by
  rw [Flow.Linear.runs_iff,screen_effect]
  constructor
  · intro ok;cases ok;exact ⟨guarded ..,rfl⟩
  rintro ⟨guards,rfl⟩
  rw [enter_eq guards]

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
