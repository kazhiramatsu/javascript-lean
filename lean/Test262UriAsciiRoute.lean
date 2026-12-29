import Test262UriAsciiSelection

/-!
Labeled continue leaves both searches immediately, preserving the exact first matching position. The number sign guard is consulted only after preceding searches fall through. Inactive phases have empty domains.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriAscii
open JsProof.Values JsProof.Objects
open UriCodec (Mode escape preserve hex)
open UriSurrogates (Make make_one decoder encoder indexed array)
open UriLiteral (Call)
open NumericSpaces (Steps)

structure Program where
  encoding : Bool
  mode : Mode
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.first (p : Program) : Text :=
  match p.mode with | .uri => reserved | .component => []

def Program.second (p : Program) : Text :=
  if p.encoding then unescaped else []

def Program.hash (p : Program) (u : Nat) := decide (p.mode = .uri ∧ u = 35)

inductive Route where
  | reserved (index : Nat)
  | unescaped (index : Nat)
  | hash
  | convert
  deriving Repr, DecidableEq, Lean.ToExpr

def route (p : Program) (u : Nat) :=
  match find u p.first with
  | some i => Route.reserved i
  | none => match find u p.second with
    | some i => Route.unescaped i
    | none => if p.hash u then Route.hash else Route.convert

inductive Filter (p : Program) (u : Nat) : Route → Prop where
  | first (hit : Searched u p.first (some i)) : Filter p u (.reserved i)
  | second (miss : Searched u p.first none) (hit : Searched u p.second (some i)) :
    Filter p u (.unescaped i)
  | numberSign (a : Searched u p.first none) (b : Searched u p.second none)
    (yes : p.hash u = true) : Filter p u .hash
  | call (a : Searched u p.first none) (b : Searched u p.second none)
    (no : p.hash u = false) : Filter p u .convert

theorem filter (p : Program) (u : Nat) : Filter p u (route p u) := by
  have first := searched u p.first
  rw [route]
  cases a : find u p.first with
  | some i => rw [a] at first;exact .first first
  | none =>
    rw [a] at first
    have second := searched u p.second
    cases b : find u p.second with
    | some i => rw [b] at second;exact .second first second
    | none =>
      rw [b] at second
      cases h : p.hash u
      · exact .call first second h
      · exact .numberSign first second h

theorem Filter.unique (ok : Filter p u r) : route p u = r := by
  rw [route]
  cases ok with
  | first hit => rw [hit.exact]
  | second a b => rw [a.exact,b.exact]
  | numberSign a b yes => rw [a.exact,b.exact,yes];rfl
  | call a b no => rw [a.exact,b.exact,no];rfl

def Program.skip (p : Program) (u : Nat) :=
  if p.encoding then UriEncode.plain p.mode u else preserve p.mode u

theorem skip_iff (p : Program) (small : u < 128) :
    p.skip u = (((find u p.first).isSome || p.hash u) || (find u p.second).isSome) := by
  obtain ⟨a,b⟩ := lists small
  obtain ⟨encoding,mode⟩ := p
  cases encoding <;> cases mode
  · change preserve .uri u = (((find u reserved).isSome || decide (Mode.uri = .uri ∧ u = 35)) || false)
    rw [Bool.or_false,← a]
    by_cases eq : u = 35
    · subst u;rfl
    rw [decide_eq_false eq,decide_eq_false (show ¬(Mode.uri = .uri ∧ u = 35) from fun h => eq h.2)]
  · rfl
  · change UriEncode.plain .uri u =
      (((find u reserved).isSome || decide (Mode.uri = .uri ∧ u = 35)) || (find u unescaped).isSome)
    rw [UriEncode.plain,decide_eq_true small,Bool.true_and,b,← a]
    by_cases eq : u = 35
    · subst u;rfl
    rw [decide_eq_false eq,decide_eq_false (show ¬(Mode.uri = .uri ∧ u = 35) from fun h => eq h.2)]
  · change UriEncode.plain .component u = (false || (find u unescaped).isSome)
    rw [UriEncode.plain,decide_eq_true small,Bool.true_and,b];rfl

theorem Filter.skipped (ok : Filter p u r) (small : u < 128) :
    p.skip u = decide (r ≠ .convert) := by
  rw [skip_iff p small]
  cases ok with
  | first hit => rw [hit.exact];rfl
  | second a b => rw [a.exact,b.exact];cases p.hash u <;> rfl
  | numberSign a b yes => rw [a.exact,b.exact,yes];rfl
  | call a b no => rw [a.exact,b.exact,no];rfl

end JsProof.Test262.UriAscii
