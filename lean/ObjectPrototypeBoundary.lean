import ObjectPrototypeChangeRules

/-! ECMA-262 (2025) §10.1.2.1, step 7. At an object with a
nonordinary [[GetPrototypeOf]], stop without reading the prototype or
calling a trap. Equality with the receiver precedes that test. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Prototypes.Boundary
variable {S : Type}

abbrev Ordinary := ObjectId → Bool

def scan (ordinary : Ordinary) (h : Heap S) (target : ObjectId) :
    Option ObjectId → Nat → Option Bool
  | none,_ => some false
  | some _,0 => none
  | some i,n+1 =>
    if i = target then some true
    else if ordinary i then (h.node i).bind fun o => scan ordinary h target o.prototype n
    else some false

inductive Follows (ordinary : Ordinary) (h : Heap S) (target : ObjectId) :
    Option ObjectId → Nat → Bool → Prop
  | nil : Follows ordinary h target none n false
  | hit : Follows ordinary h target (some target) (n+1) true
  | stop : i ≠ target → ordinary i = false → Follows ordinary h target (some i) (n+1) false
  | step : i ≠ target → ordinary i = true → h.node i = some o →
      Follows ordinary h target o.prototype n result →
      Follows ordinary h target (some i) (n+1) result

variable {ordinary : Ordinary} {h : Heap S} {target i : ObjectId} {p : Option ObjectId}
  {n : Nat} {b : Bool}

theorem Follows.run (s : Follows ordinary h target p n b) :
    scan ordinary h target p n = some b := by
  induction s with
  | nil => rw [scan]
  | hit => simp only [scan,ite_true]
  | stop other no => simp only [scan,ite_eq_right other,no,Bool.false_eq_true,ite_false]
  | step other yes node _ ih =>
    simp only [scan,ite_eq_right other,yes,ite_true,node]
    exact ih

theorem scan_iff : scan ordinary h target p n = some b ↔ Follows ordinary h target p n b := by
  refine ⟨?_,Follows.run⟩
  intro ok
  induction n generalizing p with
  | zero =>
    cases p with
    | none => cases ok;exact .nil
    | some => cases ok
  | succ n ih =>
    cases p with
    | none => cases ok;exact .nil
    | some i =>
      rw [scan] at ok
      by_cases same : i = target
      · rw [ite_eq_left same] at ok
        cases same;cases ok;exact .hit
      rw [ite_eq_right same] at ok
      by_cases yes : ordinary i = true
      · rw [ite_eq_left yes] at ok
        obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
        exact .step same yes node (ih ok)
      rw [ite_eq_right yes] at ok
      cases ok
      exact .stop same (Bool.eq_false_iff.mpr yes)

theorem scan_ordinary (h : Heap S) (target : ObjectId) (p : Option ObjectId) (n : Nat) :
    scan (fun _ => true) h target p n = walk h target p n := by
  induction n generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | none => rfl
    | some i =>
      by_cases eq : i = target
      · rw [scan,walk,ite_eq_left eq,ite_eq_left eq]
      rw [scan,walk,ite_eq_right eq,ite_eq_right eq]
      cases node : h.node i with
      | none => rfl
      | some o => exact ih _

theorem hidden (other : i ≠ target) (exotic : ordinary i = false) (h : Heap S) :
    scan ordinary h target (some i) (n+1) = some false :=
  Follows.run (.stop other exotic)

theorem one_link (link : h.node i = some o) (next : o.prototype = some j)
    (first : i ≠ target) (second : j ≠ target)
    (yes : ordinary i = true) (no : ordinary j = false) :
    scan ordinary h target (some i) (n+2) = some false := by
  refine Follows.run (.step first yes link ?_)
  rw [next]
  exact .stop second no

end JsProof.Objects.Prototypes.Boundary
