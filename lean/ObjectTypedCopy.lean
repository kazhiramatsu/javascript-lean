import ObjectTypedConstruction
import ObjectTypedTransferClone

/-!
ECMA-262 (2025) §23.2.5.1.2. The target has already acquired its ordinary
prototype. Check the source witness before the copy. Different element
types allocate a new fixed block before the content type test. Clone and
conversion both select the intrinsic ArrayBuffer, without consulting the
source's ordinary properties. Allocation success is a precondition.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Copy

open Construction (Geometry Initialized)
open DataViews (Bytes)
open Species (big)

inductive Route where
  | invalid
  | mismatch (bytes : Nat)
  | cloned (n : Nat)
  | converted (n : Nat)
  deriving Repr, DecidableEq

def plan (w : Witness) (e : Element) : Route :=
  match w.length with
  | none => .invalid
  | some n =>
    if w.view.element = e then .cloned n
    else if big w.view.element = big e then .converted n
    else .mismatch (n*e.bytes)

def geometry (n : Nat) : Geometry := ⟨none,n⟩
def target (e : Element) (n id : Nat) := (geometry n).witness e id

def Route.reply (e : Element) (id : Nat) : Route → Completion Witness
  | .invalid | .mismatch _ => .typeError
  | .cloned n | .converted n => .normal (target e n id)

inductive Path (w : Witness) (e : Element) : Route → Prop where
  | invalid : w.length = none → Path w e .invalid
  | cloned : w.length = some n → w.view.element = e → Path w e (.cloned n)
  | converted : w.length = some n → w.view.element ≠ e → big w.view.element = big e →
      Path w e (.converted n)
  | mismatch : w.length = some n → big w.view.element ≠ big e →
      Path w e (.mismatch (n*e.bytes))

variable {w : Witness} {e : Element} {route : Route} {n : Nat}

theorem plan_iff : plan w e = route ↔ Path w e route := by
  constructor
  · rintro rfl
    rw [plan]
    cases live : w.length with
    | none => exact .invalid live
    | some n =>
      dsimp only
      by_cases equal : w.view.element = e
      · rw [ite_eq_left equal];exact .cloned live equal
      · rw [ite_eq_right equal]
        by_cases same : big w.view.element = big e
        · rw [ite_eq_left same];exact .converted live equal same
        · rw [ite_eq_right same];exact .mismatch live same
  · intro step
    cases step with
    | invalid off => rw [plan,off]
    | cloned len same => rw [plan,len];dsimp only;rw [ite_eq_left same]
    | converted len other same =>
      rw [plan,len];dsimp only;rw [ite_eq_right other,ite_eq_left same]
    | mismatch len mixed =>
      rw [plan,len];dsimp only
      rw [ite_eq_right (fun eq => mixed (congrArg big eq)),ite_eq_right mixed]

theorem normal : (Path w e (.cloned n) ∨ Path w e (.converted n)) ↔
    Initialized e (.copy w) (geometry n) := by
  constructor
  · rintro (path | path)
    · cases path with
      | cloned len same => exact .copied len (congrArg big same)
    · cases path with
      | converted len _ same => exact .copied len same
  · intro ready
    cases ready with
    | copied len same =>
      by_cases equal : w.view.element = e
      · exact .inl (.cloned len equal)
      · exact .inr (.converted len equal same)

theorem rejects (live : w.length = some n) (mixed : big w.view.element ≠ big e) (id : Nat) :
    plan w e = .mismatch (n*e.bytes) ∧ Route.reply e id (plan w e) = .typeError := by
  have tag := plan_iff.mpr (.mismatch live mixed)
  rw [tag]
  exact ⟨rfl,rfl⟩

theorem returned (ready : Initialized e (.copy w) (geometry n)) (id : Nat) :
    Route.reply e id (plan w e) = .normal (target e n id) ∧
    (target e n id).length = some n := by
  refine ⟨?_,(geometry n).live _ _⟩
  rcases normal.mpr ready with path | path <;> rw [plan_iff.mpr path] <;> rfl

theorem clone (route : Path w e (.cloned n)) (id : Nat) (h : Bytes) :
    Transfer.Copied w (target e n id) 0 n n h
      (Transfer.rawCopy w (target e n id) 0 h) := by
  cases route with
  | cloned len same =>
    exact Transfer.copied same len ((geometry n).live _ _) (Nat.le_of_eq (Nat.zero_add n)) h

theorem preserve (route : Path w e (.cloned n)) (id : Nat)
    (apart : w.view.buffer ≠ id+1) (h : Bytes) (pos : Nat) :
    Transfer.rawCopy w (target e n id) 0 h w.view.buffer pos = h w.view.buffer pos :=
  (clone route id h).separate apart pos

end JsProof.Objects.TypedArrays.Copy
