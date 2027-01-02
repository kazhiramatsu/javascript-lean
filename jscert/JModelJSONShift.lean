import JModelIsolatedRead
import Test262JSONGrammar

/-!
A JSON production consumes one token and updates the predictive stack.
Acceptance has a finite token trace ending with empty stack and no
non-whitespace suffix. Rejection quantifies over every such trace rather
than treating the exhaustion of a particular token budget as an error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONShift
open Test262 JSONGrammar Values
open AsyncMachine (Ends)
open Flow.Linear (Code)
open ImmutableMachine (ask)

def scan : Code Text JSONGrammar.Token :=
  .action (fun xs => token (trim xs)) "expected a JSON token"

def advance (todo : JSONGrammar.Stack) : Code Text (JSONGrammar.Token × JSONGrammar.Stack) :=
  scan.bind fun t => ask fun _ => (shift todo t).map fun stack => (t,stack)

theorem scanned {xs ys t} : Ends scan xs t ys ↔ token (trim xs) = some (t,ys) :=
  ImmutableMachine.action

theorem shifted {todo xs t todo' ys} :
    Ends (advance todo) xs (t,todo') ys ↔
      token (trim xs) = some (t,ys) ∧ shift todo t = some todo' := by
  rw [advance,AsyncMachine.bind]
  constructor
  · rintro ⟨x,s,lexed,read⟩
    obtain ⟨m,rfl⟩ := ImmutableMachine.query.mp read
    cases found : shift todo x with
    | none => rw [found] at m; cases m
    | some k =>
      rw [found] at m
      cases m
      exact ⟨scanned.mp lexed,found⟩
  · rintro ⟨lexed,k⟩
    exact ⟨t,ys,scanned.mpr lexed,ImmutableMachine.query.mpr ⟨by rw [k]; rfl,rfl⟩⟩

inductive Path : JSONGrammar.Stack → Text → List JSONGrammar.Token → Prop where
  | finish (onlySpace : trim xs = []) : Path [] xs []
  | step (ran : Ends (advance todo) xs (t,next) rest)
      (tail : Path next rest ts) : Path todo xs (t :: ts)

theorem path {todo xs} : (∃ ts, Path todo xs ts) ↔ Derives todo xs := by
  constructor
  · rintro ⟨_,run⟩
    induction run with
    | finish ending => exact .done ending
    | step step _ tail =>
      obtain ⟨t,k⟩ := shifted.mp step
      exact .more t k tail
  · intro h
    induction h with
    | done ending => exact ⟨[],.finish ending⟩
    | more t k _ tail => obtain ⟨_,h⟩ := tail; exact ⟨_,.step (shifted.mpr ⟨t,k⟩) h⟩

theorem unique {todo xs ts us} (one : Path todo xs ts) (two : Path todo xs us) :
    ts = us := by
  induction one generalizing us with
  | finish =>
    cases two with
    | finish => rfl
    | step step _ => cases (shifted.mp step).2
  | step a _ ih =>
    cases two with
    | finish => cases (shifted.mp a).2
    | step b tail =>
      obtain ⟨e,rfl⟩ := AsyncMachine.unique a b
      cases e
      exact congrArg (_ :: ·) (ih tail)

def Validated (xs : Text) := ∃ ts, Path [.value] xs ts

theorem validated {xs} : Validated xs ↔ Valid xs := path

theorem bounded {n xs b} (run : recognize n [.value] xs = some b) :
    Validated xs ↔ b = true := validated.trans (recognized run)

end JsProof.JSCert.Registered.JSONShift
