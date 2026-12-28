import ObjectEnumerateOrdinary

/-! The projection query has no access to a result expectation.
For every ordinary object, both string-name projections yield only
its own keys. This holds independently of extra own fields, their
enumerability, and the contents of the receiver's prototype chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate

def selectName (all : Bool) (o : Object) : Key → Option Value :=
  if all then onlyNames else visible o

def stringsOf (all : Bool) (o : Object) := o.ownKeys.filterMap (selectName all o)

theorem selected {all o k v} (yes : selectName all o k = some v) :
    ∃ s, k = .string s ∧ v = .primitive (.text s) := by
  cases k with
  | symbol => cases all <;> cases yes
  | string s =>
    cases all with
    | true => cases yes; exact ⟨s,rfl,rfl⟩
    | false =>
      change visible o (.string s) = some v at yes
      rw [visible] at yes
      split at yes <;> cases yes
      exact ⟨s,rfl,rfl⟩

theorem locate {all o v} {ks : List Key} (yes : v ∈ ks.filterMap (selectName all o)) :
    ∃ k, k ∈ ks ∧ selectName all o k = some v := by
  induction ks with
  | nil => cases yes
  | cons k rest ih =>
    rw [List.filterMap_cons] at yes
    cases kept : selectName all o k with
    | none =>
      rw [kept] at yes
      obtain ⟨j,inside,eq⟩ := ih yes
      exact ⟨j,.tail _ inside,eq⟩
    | some value =>
      rw [kept] at yes
      cases yes with
      | head => exact ⟨k,.head _,kept⟩
      | tail _ inside =>
        obtain ⟨j,member,eq⟩ := ih inside
        exact ⟨j,.tail _ member,eq⟩

theorem selected_own {all o v} (yes : v ∈ stringsOf all o) :
    ∃ s, v = .primitive (.text s) ∧ (o.own (.string s)).isSome = true := by
  obtain ⟨k,member,hit⟩ := locate yes
  obtain ⟨s,rfl,rfl⟩ := selected hit
  exact ⟨s,rfl,(o.mem_ownKeys _).mp member⟩

theorem item_at {xs : List Value} {n : Nat} (lt : n < xs.length) :
    ∃ v, element xs n = some v ∧ v ∈ xs := by
  induction xs generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨x,rfl,.head _⟩
    | succ n =>
      obtain ⟨v,atIndex,inside⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨v,atIndex,.tail _ inside⟩

theorem owned_at {all : Bool} {o : Object} {n : Nat} (lt : n < (stringsOf all o).length) :
    ∃ name, element (stringsOf all o) n = some (.primitive (.text name)) ∧
      (o.own (.string name)).isSome = true := by
  obtain ⟨v,atIndex,inside⟩ := item_at lt
  obtain ⟨s,rfl,hit⟩ := selected_own inside
  exact ⟨s,atIndex,hit⟩

theorem filtered_limit {all o} (keys : List Key) :
    (keys.filterMap (selectName all o)).length ≤ keys.length := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [List.filterMap_cons]
    cases selectName all o k with
    | some => exact Nat.succ_le_succ ih
    | none => exact Nat.le_succ_of_le ih

end JsProof.Objects.Enumerate
