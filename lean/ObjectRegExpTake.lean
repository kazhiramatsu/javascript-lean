import ObjectRegExpConsumption
import ObjectAssignPlan

/-! A sufficient prefix checker for the continuation semantics.
It may decline a prefix needing backtracking across alternatives.
A successful certificate holds for every unseen remainder. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Objects.RegExpCore.Consumption
open Values (Text)

abbrev Reader := Bool → Text → Option Text

def fixed (f : Reader) : Nat → Reader
  | 0 => fun _ s => some s
  | n+1 => fun start s => do fixed f n false (← f start s)

def take : Pattern → Reader
  | .empty => fun _ s => some s
  | .position last => fun start s => if start && !last then some s else none
  | .one c => fun _ s => match s with
    | [] => none
    | u::rest => if c.accepts false u then some rest else none
  | .seq a b => fun start s => do take b false (← take a start s)
  | .alt a b => fun start s => take a start s <|> take b start s
  | .group _ p => take p
  | .times n hi _ p => if hi = some n then fixed (take p) n else fun _ _ => none

def Sound (f : Reader) (m : Matcher) :=
  ∀ start s t, f start s = some t → Consumes m start s t

theorem fixed_sound {f : Reader} {r : Repeat} (ok : Forward r.body) (body : Sound f r.body)
    (n : Nat) : Sound (fixed f n) (r.run n (some n)) := by
  induction n with
  | zero =>
    intro start s t hit
    cases hit
    exact zero ok _ _
  | succ n ih =>
    intro start s t hit
    rw [fixed] at hit
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp hit
    exact required ok (by intro h; cases h) (body _ _ _ head) (ih false _ _ tail)

theorem taken (p : Pattern) : Sound (take p) (compile false p) := by
  induction p with
  | empty =>
    intro start s t hit
    cases hit
    exact skip _ _
  | position last =>
    intro start s t hit
    cases last <;> cases start <;> cases hit
    exact beginAt _
  | one c =>
    intro start s t hit
    cases s with
    | nil => cases hit
    | cons u s =>
      change (if c.accepts false u then some s else none) = some t at hit
      cases eq : c.accepts false u with
      | false => rw [eq] at hit; cases hit
      | true => rw [eq] at hit; cases hit; exact atom eq
  | seq a b left right =>
    intro start s t hit
    rw [take] at hit
    obtain ⟨u,head,tail⟩ := Assign.bind_some_iff.mp hit
    exact seq (left _ _ _ head) (right false _ _ tail)
  | alt a b first second =>
    intro start s t hit
    change (take a start s <|> take b start s) = some t at hit
    cases eq : take a start s with
    | none =>
      rw [eq] at hit
      exact alt_right _ (second _ _ _ hit)
    | some u =>
      rw [eq] at hit
      cases hit
      exact alt_left (first _ _ _ eq) _
  | group i p inner =>
    intro start s t hit
    rw [take] at hit
    exact group i (inner _ _ _ hit)
  | times n hi g p inner =>
    intro start s t hit
    rw [take] at hit
    by_cases eq : hi = some n
    · subst hi
      rw [ite_eq_left rfl] at hit
      exact fixed_sound (r := ⟨compile false p,p.slots,g⟩) (compiled false p) inner n start s t hit
    · rw [ite_eq_right eq] at hit
      cases hit

end JsProof.Objects.RegExpCore.Consumption
