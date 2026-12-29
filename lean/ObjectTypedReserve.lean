import ObjectTypedInput

/-!
ECMA-262 2025 §§6.2.9.1, 23.2.5.1.5–6 and 25.1.3.1.
AllocateTypedArrayBuffer multiplies mathematical integers. The
CreateByteDataBlock size check is strict. Only requests within the
limit can consult a resource answer. This gate returns the reservation
size on success. It neither materializes bytes nor invokes source reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Reserve

open ArraySearch (limit)

inductive Decision where
  | excessive
  | unavailable
  | proceed (bytes : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

def gate (e : Element) (n : Nat) (available : Bool) : Decision :=
  let bytes := n * e.bytes
  if limit < bytes then .excessive
  else if available then .proceed bytes else .unavailable

inductive Reserved (e : Element) (n : Nat) (available : Bool) : Decision → Prop where
  | excessive : limit < n*e.bytes → Reserved e n available .excessive
  | unavailable : n*e.bytes ≤ limit → available = false → Reserved e n available .unavailable
  | proceed : n*e.bytes ≤ limit → available = true → Reserved e n available (.proceed (n*e.bytes))

variable {e : Element} {n : Nat} {available : Bool} {d : Decision}

theorem gate_iff : gate e n available = d ↔ Reserved e n available d := by
  unfold gate
  dsimp only
  constructor
  · intro eq
    subst d
    by_cases oversized : limit < n*e.bytes
    · rw [ite_eq_left oversized]
      exact .excessive oversized
    · rw [ite_eq_right oversized]
      cases available
      · exact .unavailable (Nat.le_of_not_gt oversized) rfl
      · exact .proceed (Nat.le_of_not_gt oversized) rfl
  · intro result
    cases result with
    | excessive large => rw [ite_eq_left large]
    | unavailable fits no => rw [ite_eq_right (Nat.not_lt.mpr fits),no];rfl
    | proceed fits yes => rw [ite_eq_right (Nat.not_lt.mpr fits),yes];rfl

theorem Reserved.unique {other : Decision} (x : Reserved e n available d)
    (y : Reserved e n available other) : d = other :=
  (gate_iff.mpr x).symm.trans (gate_iff.mpr y)

def Decision.rangeError : Decision → Bool
  | .excessive | .unavailable => true
  | .proceed _ => false

theorem range_iff :
    (gate e n available).rangeError = true ↔ limit < n*e.bytes ∨ available = false := by
  by_cases oversized : limit < n*e.bytes
  · rw [gate_iff.mpr (.excessive oversized)]
    exact ⟨fun _ => .inl oversized,fun _ => rfl⟩
  · have fit := Nat.le_of_not_gt oversized
    cases available with
    | false => rw [gate_iff.mpr (.unavailable fit rfl)];exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
    | true =>
      rw [gate_iff.mpr (.proceed fit rfl)]
      exact ⟨(fun bad => by cases bad),fun bad => by cases bad with
        | inl h => exact False.elim (oversized h)
        | inr h => cases h⟩

-- At the cap, a one-byte element does not force CreateByteDataBlock
-- to throw. This distinction remains visible after ToLength clamps.
theorem one_byte (width : e.bytes = 1) :
    Reserved e limit true (.proceed limit) ∧ Reserved e limit false .unavailable := by
  have total : limit * e.bytes = limit := by rw [width,Nat.mul_one]
  have fit := Nat.le_of_eq total
  have yes : Reserved e limit true (.proceed (limit * e.bytes)) := .proceed fit rfl
  rw [total] at yes
  exact ⟨yes,.unavailable fit rfl⟩

theorem wider (width : 1 < e.bytes) (availability : Bool) :
    Reserved e limit availability .excessive := by
  have large := Nat.mul_lt_mul_of_pos_left width (show 0 < limit by decide)
  rw [Nat.mul_one] at large
  exact .excessive large

theorem requires_resource (width : e.bytes = 1) :
    (gate e limit available).rangeError = true ↔ available = false := by
  rw [range_iff,width,Nat.mul_one]
  exact ⟨fun h => h.resolve_left (Nat.lt_irrefl _),Or.inr⟩

-- If the caller proceeds to the existing object-input build, the
-- recorded capacity agrees with precisely the approved data size.
theorem attached {S : Type} (ops : ObjectInput.Ops S) (id : ObjectId)
    (h t : Heap S) (route : Static.Route) (q : Static.Frame) (bytes : Nat)
    (ok : Reserved e route.size available (.proceed bytes))
    (made : ObjectInput.Built ops e id h route t q) :
    (ObjectInput.record e id route.size h).capacity = .live bytes ∧ bytes ≤ limit ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length = some {} := by
  cases ok with
  | proceed small _ => exact ⟨rfl,small,made.2.2.1,made.2.2.2.1⟩

end JsProof.Objects.TypedArrays.Reserve
