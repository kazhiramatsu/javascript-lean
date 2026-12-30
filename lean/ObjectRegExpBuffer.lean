import ObjectRegExpBoundary

/-! TC39 RegExp buffer boundaries, Stage 3 draft of July 10, 2026.
A boundary sees the entire subject, independent of the multiline flag
or the lastIndex used to start a search. The matcher passes the original
state, including captures, to its continuation without consuming input.
Here the input elements are Unicode code points. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBuffer
open Values (Text)
open RegExpCore (Cursor Matcher Forward)

inductive Anchor where
  | start | stop | terminal
  deriving DecidableEq, Repr, Lean.ToExpr

def Anchor.letter : Anchor → Char
  | .start => 'A' | .stop => 'z' | .terminal => 'Z'

def Anchor.units (a : Anchor) : Text := [92,a.letter.toNat]

def terminator (c : Nat) :=
  decide (c = 10) || decide (c = 13) || decide (c = 8232) || decide (c = 8233)

def finalTail : Text → Bool
  | [] => true
  | [c] => terminator c
  | [a,b] => decide (a = 13 ∧ b = 10)
  | _ => false

def Anchor.accept (a : Anchor) (index : Nat) (rest : Text) :=
  match a with
  | .start => decide (index = 0)
  | .stop => rest.isEmpty
  | .terminal => finalTail rest

inductive Accepted : Anchor → Nat → Text → Prop where
  | atStart : Accepted .start 0 tail
  | atEnd : Accepted .stop i []
  | finalEnd : Accepted .terminal i []
  | finalUnit : terminator c = true → Accepted .terminal i [c]
  | finalPair : Accepted .terminal i [13,10]

theorem accept_iff : a.accept i tail = true ↔ Accepted a i tail := by
  constructor
  · cases a with
    | start =>
      intro h
      have z : i = 0 := of_decide_eq_true h
      cases z;exact .atStart
    | stop =>
      cases tail with
      | nil => exact fun _ => .atEnd
      | cons => intro no;cases no
    | terminal =>
      cases tail with
      | nil => exact fun _ => .finalEnd
      | cons c rest =>
        cases rest with
        | nil => exact .finalUnit
        | cons d more =>
          cases more with
          | nil =>
            intro h
            have both : c = 13 ∧ d = 10 := of_decide_eq_true h
            obtain ⟨rfl,rfl⟩ := both
            exact .finalPair
          | cons => intro no;cases no
  · intro h
    cases h with
    | atStart | atEnd | finalEnd | finalPair => rfl
    | finalUnit known => exact known

def Anchor.matcher (a : Anchor) : Matcher := fun x k =>
  if a.accept x.index x.rest then k x else none

theorem Anchor.forward (a : Anchor) : Forward a.matcher := by
  constructor
  · intro x k y good
    rw [matcher] at good
    split at good
    · exact ⟨x,.refl x,good⟩
    · cases good
  · intro x k l agree
    rw [matcher,matcher,agree x (.refl x)]

theorem zero_width {a : Anchor} {x : Cursor} :
    a.matcher x k = some y ↔ Accepted a x.index x.rest ∧ k x = some y := by
  rw [Anchor.matcher,← accept_iff]
  by_cases ok : a.accept x.index x.rest = true
  · rw [ite_eq_left ok];exact ⟨fun hit => ⟨ok,hit⟩,And.right⟩
  · rw [ite_eq_right ok];exact ⟨(fun no => nomatch no),fun h => False.elim (ok h.1)⟩

theorem crlf_positions (i : Nat) :
    Anchor.terminal.accept i [13,10] = true ∧
    Anchor.terminal.accept (i+1) [10] = true ∧
    Anchor.terminal.accept (i+2) [] = true ∧
    Anchor.terminal.accept i [10,10] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem line_independent (i : Nat) (rest : Text) :
    Anchor.start.accept (i+1) rest = false ∧
    Anchor.stop.accept i (c::rest) = false := ⟨rfl,rfl⟩

end JsProof.Objects.RegExpBuffer
