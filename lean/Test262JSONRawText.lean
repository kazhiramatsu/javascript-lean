import ObjectJSONRawBrand
import Test262JSONDirect

/-! Entry and exit code units are checked before ParseJSON. The
lexeme bounds are those in ECMA-262 (2026) §25.5.3. They immediately
exclude leading and trailing JSON whitespace and containers. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRaw
open Objects
open Values (Text)
open Objects.JSONRaw (State create)
open Objects.Assign (bind_some_iff)

def endChar (u : Nat) : Bool :=
  (97 ≤ u && u ≤ 122) || (48 ≤ u && u ≤ 57) || u == 34

def firstChar (u : Nat) : Bool := endChar u || u == 45

def lastAllowed : Text → Bool
  | [] => false
  | [u] => endChar u
  | _::rest => lastAllowed rest

def edges : Text → Bool
  | [] => false
  | u::rest => firstChar u && lastAllowed (u::rest)

theorem last_append (xs : Text) (u : Nat) : lastAllowed (xs ++ [u]) = endChar u := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil => rfl
    | cons => exact ih

theorem bad_start {u} (bad : firstChar u = false) (xs : Text) :
    edges (u::xs) = false := by rw [edges,bad];rfl

theorem bad_end {u} (bad : endChar u = false) (xs : Text) :
    edges (xs ++ [u]) = false := by
  cases xs with
  | nil => rw [List.nil_append,edges,lastAllowed,bad,Bool.and_false]
  | cons x xs =>
    have h := last_append (x::xs) u
    rw [List.cons_append] at h
    rw [List.cons_append,edges,h,bad,Bool.and_false]

inductive Result where
  | syntaxError
  | typeError
  | made (i : ObjectId) (t : State)

def construct (s : State) (xs : Text) : Option Result := do
  if edges xs then
    match ← JSONGrammar.parseText xs with
    | .normal (.primitive _) _ =>
      let (i,t) := create s xs
      return .made i t
    | .syntaxError => return .syntaxError
    | _ => none
  else return .syntaxError

def Valid (xs : Text) : Prop :=
  edges xs = true ∧ JSONGrammar.Valid xs ∧ ∃ d h, JSONGrammar.Meaning xs (.primitive d) h

def Invalid (xs : Text) : Prop := edges xs = false ∨ ¬ JSONGrammar.Valid xs

inductive Constructed (s : State) (xs : Text) : Result → Prop where
  | bad : Invalid xs → Constructed s xs .syntaxError
  | success : Valid xs → create s xs = (i,t) → Constructed s xs (.made i t)

theorem constructed {s xs out} (ok : construct s xs = some out) :
    Constructed s xs out := by
  unfold construct at ok
  cases boundary : edges xs with
  | false =>
    rw [boundary] at ok
    cases ok
    exact .bad (.inl boundary)
  | true =>
    rw [boundary,ite_eq_left rfl] at ok
    obtain ⟨r,parsed,last⟩ := bind_some_iff.mp ok
    cases JSONGrammar.parsed_text parsed with
    | invalid invalid => cases last; exact .bad (.inr invalid)
    | @normal v h valid value =>
      cases v with
      | primitive d =>
        cases last
        exact .success ⟨boundary,valid,d,h,value⟩ rfl
      | _ => cases last

theorem no_error {s xs i t} (ok : construct s xs = some (.made i t)) :
    Valid xs ∧ create s xs = (i,t) ∧
      Objects.JSONRaw.isRaw t (.object i) = true ∧
      t.node i = some (Objects.JSONRaw.frozen xs) := by
  cases constructed ok with
  | success valid same =>
    refine ⟨valid,same,?_,?_⟩
    · have brand := Objects.JSONRaw.branded s xs
      rw [same] at brand
      exact brand
    · have facts := Objects.JSONRaw.created s xs
      rw [same] at facts
      exact facts.2.1

theorem refusal {s xs} (ok : construct s xs = some .syntaxError) :
    Invalid xs := by cases constructed ok with | bad h => exact h

theorem boundary_failure (s : State) {xs} (bad : edges xs = false) :
    construct s xs = some .syntaxError := by
  rw [construct,bad]
  rfl

end JsProof.Test262.JSONRaw
