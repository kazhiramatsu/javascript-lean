import Test262StringSplitApply

/-! All fields are fresh, dense data properties. The length is the
Array exotic length. The constructor check uses an inherited [[Get]].
Each loop index is small enough for exact binary64 increments. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSplit
open Objects
open Values (Text Number)
open StringScripts (State World getter)

def slots (xs : List Text) : Arrays.Slots :=
  xs.map fun s => some (.primitive (.text s))

theorem slot (xs : List Text) (i : Nat) (ok : i < xs.length) :
    Arrays.slot (slots xs) i = some (.primitive (.text xs[i])) := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i ok)
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ ok)

def Dense (o : Object) (xs : List Text) : Prop :=
  o.prototype = some 1 ∧ xs.length ≤ Arrays.maxLength ∧
    Arrays.lengthOf o = some (xs.length,true) ∧
    ∀ i (hi : i < xs.length),
      o.own (Assign.indexKey i) = some (Descriptor.fresh (.primitive (.text xs[i]))) ∧
      ArraySearch.truncate (.ofNat i) = .natural i

theorem dense (ok : Arrays.literal (some 1) (slots xs) = some o) : Dense o xs := by
  have eq : (slots xs).length = xs.length := by unfold slots; rw [List.length_map]
  obtain ⟨size,proto⟩ := Arrays.literal_length ok
  rw [eq] at size
  have bound : xs.length ≤ Arrays.maxLength := by
    unfold Arrays.literal at ok
    split at ok
    next small => rwa [eq] at small
    next => cases ok
  refine ⟨proto,bound,size,?_⟩
  intro i hi
  have idx := Nat.lt_of_lt_of_le hi bound
  rw [Arrays.literal_slot ok i idx,slot xs i hi]
  exact ⟨rfl,ArraySearch.trunc_nat (Nat.le_trans (Nat.le_of_lt idx) (by decide))⟩

def create (h : World) (xs : List Text) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some 1) (slots xs)
  let (i,t) := h.allocate o
  let (.normal f,u) ← StringScripts.lookup t i (PrimitiveHome.key "constructor") | none
  if f = arrayFn then return (i,u) else none

def Created (h : World) (xs : List Text) (i : ObjectId) (u : World) :=
  ∃ o t, Arrays.literal (some 1) (slots xs) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧ Dense o xs ∧
    Get getter t i (PrimitiveHome.key "constructor") (.object i) 3 (.normal arrayFn,u)

theorem created (ok : create h xs = some (i,u)) : Created h xs i u := by
  obtain ⟨o,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨out,read,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next f t =>
    split at rest
    next yes =>
      subst f
      cases rest
      exact ⟨o,_,built,rfl,h.allocate_fresh o,h.node_allocate o,dense built,
        StringScripts.lookup_iff.mp read⟩
    next => cases rest
  next => cases rest

theorem unchanged (ok : Created h xs i u) : ∃ o, u.node i = some o ∧ Dense o xs := by
  obtain ⟨o,t,_,_,_,node,properties,_,_,read⟩ := ok
  generalize Option.map _ _ = hit at read
  cases read
  exact ⟨o,node,properties⟩

end JsProof.Test262.StringSplit
