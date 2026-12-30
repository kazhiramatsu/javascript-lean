import ObjectDynamicFunction

/-! ECMA-262 §20.2.1.1.1 and B.1.1. The Annex B extension is enabled
for this Script grammar. The admitted fields contain whitespace and at
most one HTML comment. A bare close at the start of FormalParameters
begins with the decrement token and cannot begin a BindingElement.
A comment may contain other text, but no code can follow it. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DynamicComment
open Values (Text)
open DynamicFunction (Source)

def lt (u : Nat) : Bool := u == 10 || u == 13 || u == 8232 || u == 8233
def ws (u : Nat) : Bool := u == 32 || u == 9 || u == 11 || u == 12

def tail : Text → Bool
  | [] => true
  | c :: s => if lt c then s.all (fun d => lt d || ws d) else tail s

inductive Field where
  | empty
  | decrement
  deriving DecidableEq, Lean.ToExpr

def marker (line : Bool) : Text → Option Field
  | 60 :: 33 :: 45 :: 45 :: rest => if tail rest then some .empty else none
  | 45 :: 45 :: 62 :: rest =>
    if tail rest then some (if line then .empty else .decrement) else none
  | _ => none

def scan (line : Bool) : Text → Option Field
  | [] => some .empty
  | c :: rest =>
    if lt c then scan true rest else if ws c then scan line rest else marker line (c :: rest)

inductive Parses : Bool → Text → Field → Prop where
  | blank : Parses line [] .empty
  | space : ws c = true → lt c = false → Parses line rest f → Parses line (c :: rest) f
  | newline : lt c = true → Parses true rest f → Parses line (c :: rest) f
  | opening : tail rest = true → Parses line (60 :: 33 :: 45 :: 45 :: rest) .empty
  | closing : tail rest = true → Parses true (45 :: 45 :: 62 :: rest) .empty
  | invalid : tail rest = true → Parses false (45 :: 45 :: 62 :: rest) .decrement

theorem marked {line : Bool} {s : Text} {result : Field}
    (ok : marker line s = some result) : Parses line s result := by
  unfold marker at ok
  split at ok
  · split at ok
    next valid => cases ok; exact .opening valid
    next => cases ok
  · split at ok
    next valid =>
      cases line with
      | true => cases ok; exact .closing valid
      | false => cases ok; exact .invalid valid
    next => cases ok
  · cases ok

theorem scan_iff {line : Bool} {s : Text} {result : Field} :
    scan line s = some result ↔ Parses line s result := by
  constructor
  · intro ok
    induction s generalizing line with
    | nil => cases ok; exact .blank
    | cons c s ih =>
      rw [scan] at ok
      split at ok
      next nl => exact .newline nl (ih ok)
      next no =>
        split at ok
        next space => exact .space space (Bool.eq_false_iff.mpr no) (ih ok)
        next => exact marked ok
  · intro parsed
    induction parsed with
    | blank => rfl
    | opening valid =>
      rw [scan,ite_eq_right (by decide),ite_eq_right (by decide),marker,ite_eq_left valid]
    | closing valid =>
      rw [scan,ite_eq_right (by decide),ite_eq_right (by decide),marker,ite_eq_left valid];rfl
    | invalid valid =>
      rw [scan,ite_eq_right (by decide),ite_eq_right (by decide),marker,ite_eq_left valid];rfl
    | space space nl _ ih =>
      rw [scan,ite_eq_right (by rw [nl];decide),ite_eq_left space];exact ih
    | newline nl _ ih => rw [scan,ite_eq_left nl];exact ih

def bodyText (src : Source) : Text := 10 :: (src.body ++ [10])

/-- No tokens can bleed into a delimiter in the assembled function.
The virtual LF at the end of the formal list is only present at this
stage. Each field must also have passed its independent parsing goal. -/
def EmptyFunction (src : Source) : Prop :=
  Parses false src.parameters .empty ∧
  Parses false (bodyText src) .empty ∧
  Parses false (src.parameters ++ [10]) .empty

theorem wrapped_close (rest : Text) (ok : tail (rest ++ [10]) = true) :
    Parses false (bodyText ⟨[],45 :: 45 :: 62 :: rest⟩) .empty :=
  .newline rfl (.closing ok)

theorem unwrapped_close (rest : Text) (ok : tail rest = true) :
    Parses false (45 :: 45 :: 62 :: rest) .decrement ∧
    ¬ Parses false (45 :: 45 :: 62 :: rest) .empty := by
  refine ⟨.invalid ok,fun valid => ?_⟩
  have eq := (scan_iff.mpr (.invalid ok)).symm.trans (scan_iff.mpr valid)
  cases eq

end JsProof.Objects.DynamicComment
