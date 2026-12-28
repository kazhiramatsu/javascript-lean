import ObjectDateNumber

/-!
A numeric invocation supplies a nonempty list of at most the formal
arity. Binding the arguments in this order recovers the checked list from
their binary64 representations. The edit can return NaN with or without
a write. The current slot distinguishes those two outcomes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

def Epoch.inRange : Epoch → Bool
  | .finite n => decide (-limit ≤ n ∧ n ≤ limit)
  | .invalid => true

theorem Epoch.valid {e : Epoch} (ok : e.inRange = true) : e.Valid := by
  cases e with
  | invalid => trivial
  | finite n => rw [inRange,decide_eq_true_eq] at ok; exact ok

def Edit.slot (prior : Epoch) : Edit → Epoch
  | .leave => prior
  | .store x => x

theorem Edit.updated {S : Type} (a : Edit) {w : World S} {i old}
    (prior : w.internal i = some old) :
    (a.after w i).internal i = some (a.slot old) := by
  cases a with
  | leave => exact prior
  | store e => exact w.put_here i e

def numericEdit (m : Method) (e : Epoch) (ns : List Epoch) : Option Edit :=
  if m.listed && !ns.isEmpty && decide (ns.length ≤ m.arity) && ns.all Epoch.safe then
    match edit m e ns with
    | some a => if a.result.inRange then some a else none
    | none => none
  else none

structure Calculated (m : Method) (e : Epoch) (ns : List Epoch) (a : Edit) : Prop where
  listed : m.listed = true
  positive : m.arity ≠ 0
  small : ns.all Epoch.safe = true
  take : supplied m (ns.map Epoch.value) = ns.map Epoch.value
  operation : edit m e ns = some a
  valid : a.result.Valid

theorem calculated {m e ns a} (ok : numericEdit m e ns = some a) : Calculated m e ns a := by
  unfold numericEdit at ok
  split at ok
  · next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨listed,nonempty⟩,bound⟩,small⟩ := h
    cases op : edit m e ns with
    | none => rw [op] at ok; cases ok
    | some b =>
      rw [op] at ok
      change (if b.result.inRange then some b else none) = some a at ok
      split at ok
      · next valid =>
        cases ok
        refine ⟨listed,?_,small,?_,op,Epoch.valid valid⟩
        · intro bad
          rw [bad] at bound
          have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
          rw [emp] at nonempty
          cases nonempty
        · rw [supplied,List.isEmpty_map,nonempty,ite_eq_right (by decide : ¬ false = true)]
          exact List.take_of_length_le (by rw [List.length_map]; exact bound)
      · cases ok
  · cases ok

theorem Calculated.run {m e ns a} {w : World S} {i : ObjectId}
    (proof : Calculated m e ns a) (slot : w.internal i = some e) :
    Update m numeric w i (ns.map Epoch.value) (.normal a.result) (a.after w i) := by
  refine Update.normal slot proof.positive ?_ proof.operation
  rw [proof.take]
  exact numeric_many proof.small w

end JsProof.Objects.Dates
