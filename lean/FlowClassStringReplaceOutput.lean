import FlowClassStringReplaceExpansion
import FlowClassConfirm
import Test262StringReplace

/-! The checker has a preallocation budget beyond JavaScript's string
    length limit. Switch this guard independently to derive an exact
    checker trace and a trace for the unrestricted semantic judgment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplace.ReplaceFlow
open Objects
open Objects.Strings.Replacement
open Values (Text Datum)
open Flow.Linear (Code effect sequence machine fetch insist Confirms expectTrue)
open Flow.Linear.Query (Reads)
open Flow.TextReplacement (findAll indices fill filled)
variable {W : Type}

def fits (s tpl : Text) (is : List Nat) :=
  decide (s.length + is.length * tpl.length * max 1 s.length ≤ 65536)

def emit (limited : Bool) (m : Mode) (s q tpl : Text) : Code W Text :=
  (findAll m s q).bind fun is =>
    insist (!limited || fits s tpl is) <|
      (fill s q tpl 0 is).bind fun out =>
        insist (Strings.allowed out) (.done out)

def emitted (limited : Bool) (m : Mode) (s q tpl : Text) : Option Text :=
  if limited then build m s q tpl
  else
    let out := applyText m s q tpl
    if Strings.allowed out then some out else none

theorem emit_effect (limited m s q tpl) (h : W) :
    Reads h (emit limited m s q tpl) (emitted limited m s q tpl) := by
  rw [Reads,emit,sequence,indices]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Flow.Linear.test]
  have result : effect ((fill s q tpl 0 (positions m s q)).bind fun out =>
      insist (Strings.allowed out) (.done out)) h =
      if Strings.allowed (applyText m s q tpl) then some (applyText m s q tpl,h) else none := by
    rw [sequence,filled]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    unfold applyText
    cases Strings.allowed (assemble s q tpl 0 (positions m s q)) <;> rfl
  rw [result,emitted]
  cases limited with
  | false =>
    dsimp only
    cases Strings.allowed (applyText m s q tpl) <;> rfl
  | true =>
    rw [guard,ite_eq_left (show true = true from rfl)]
    dsimp only [build]
    by_cases ok : s.length + (positions m s q).length * tpl.length * max 1 s.length ≤ 65536
    · rw [ite_eq_left (show (!true || fits s tpl (positions m s q)) = true from decide_eq_true ok),ite_eq_left ok]
      unfold applyText
      cases Strings.allowed (assemble s q tpl 0 (positions m s q)) <;> rfl
    have no : (!true || fits s tpl (positions m s q)) ≠ true := fun bad => ok (of_decide_eq_true bad)
    rw [ite_eq_right no,ite_eq_right ok]
    rfl

theorem emitted_iff {m s q tpl w} :
    emitted false m s q tpl = some w ↔ Replaced m s q tpl w ∧ Text.Representable w := by
  rw [emitted,← apply_iff]
  dsimp only
  cases ok : Strings.allowed (applyText m s q tpl) with
  | false =>
    constructor
    · intro impossible; cases impossible
    rintro ⟨rfl,safe⟩
    rw [Strings.allowed_iff.mpr safe] at ok
    cases ok
  | true =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,Strings.allowed_iff.mp ok⟩
    rintro ⟨rfl,_⟩; rfl

end JsProof.Test262.StringReplace.ReplaceFlow
