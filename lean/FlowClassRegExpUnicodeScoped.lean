import FlowClassRegExpUnicodeBounds

/-! The parsed language always meets the scan bounds, even
    when nested among independent direct calls. -/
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

open Parser
open Objects
open TypedArrayBrands (Tokens)

private def finish (a b : Nat) (s : String) : List Test × Tokens → Option (Body × Tokens)
  | (conditions,.rp :: .lc :: tail) => do
    let ((before,after),rest) ← argument s tail
    return (⟨a,b,conditions,before,after⟩,← message s rest)
  | _ => none

theorem inner_bounds {fs idx a b ts body rest}
    (ok : inner fs idx a b ts = some (body,rest)) : body.low = a ∧ body.high = b := by
  apply Decidable.byContradiction
  intro no
  suffices inner fs idx a b ts = none by rw [this] at ok; cases ok
  apply inner.eq_2
  intro s arg tail eq
  cases eq
  rw [inner.eq_1] at ok
  obtain ⟨_,_,drill⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,_,got⟩ := Assign.bind_some_iff.mp drill
  change finish a b s out = some (body,rest) at got
  suffices finish a b s out = none by rw [this] at got; cases got
  apply finish.eq_2
  intro tests rem eq
  cases eq
  rw [finish.eq_1] at got
  obtain ⟨⟨⟨_,_⟩,_⟩,_,read⟩ := Assign.bind_some_iff.mp got
  obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp read
  cases last
  exact no ⟨rfl,rfl⟩

theorem loop_bounds {fs ts body rest}
    (ok : Parser.loop fs ts = some (body,rest)) :
    body.low ≤ body.high ∧ body.high < 128 := by
  apply Decidable.byContradiction
  intro no
  suffices Parser.loop fs ts = none by rw [this] at ok; cases ok
  apply Parser.loop.eq_2
  intro idx a t b inc tail eq
  cases eq
  rw [Parser.loop.eq_1] at ok
  obtain ⟨_,yes,form⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨lo,hi⟩ := inner_bounds form
  apply no
  rw [lo,hi]
  have guarded : ∀ {b : Bool} {u : Unit}, guard b = some u → b = true := by
    intro g u hit; cases g
    · cases hit
    rfl
  have packed := guarded yes
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp packed).1).2,
    of_decide_eq_true (Bool.and_eq_true_iff.mp packed).2⟩

private def stepRows (fs : Functions) (seen : Bool) (n : Nat) (ts : Tokens) : Option Program :=
  if let .word "for" :: _ := ts then do
    let (b,rest) ← Parser.loop fs ts
    return .loop b :: (← rows fs true n rest)
  else do
    let (x,rest) ← RegExpUnicodeError.Parser.row ts
    return .direct x :: (← rows fs seen n rest)

private def isFor (x : Lex.Kind) : Decidable (x = .word "for") := by
  cases x with
  | word w =>
    if yes : w = "for" then exact .isTrue (by cases yes; rfl)
    else exact .isFalse (fun no => yes (Lex.Kind.word.inj no))
  | _ => exact .isFalse (fun no => by cases no)

theorem rows_scope {fs seen n ts p} (ok : rows fs seen n ts = some p) : scope p := by
  induction n generalizing seen ts p with
  | zero =>
    cases ts with
    | nil => cases seen <;> cases ok; trivial
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases seen <;> cases ok; trivial
    | cons x xs =>
      change stepRows fs seen n (x :: xs) = some p at ok
      letI := isFor x
      by_cases hit : x = .word "for"
      · cases hit
        rw [stepRows.eq_1] at ok
        obtain ⟨⟨_,_⟩,read,more⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,rest,hit⟩ := Assign.bind_some_iff.mp more
        cases hit
        exact ⟨loop_bounds read,ih rest⟩
      rw [stepRows.eq_2 _ _ _ _ (fun _ eq => hit (List.cons.inj eq).1)] at ok
      obtain ⟨⟨_,_⟩,_,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,rest,hit⟩ := Assign.bind_some_iff.mp more
      cases hit
      rw [scope]
      exact ih rest

theorem parsed_iff {ts p} (ok : parse ts = some p) : Complete p ↔ check p = true := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Assign.bind_some_iff.mp ok
  exact complete_check (rows_scope rest)

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
