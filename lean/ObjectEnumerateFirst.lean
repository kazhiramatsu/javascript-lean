import ObjectEnumerateMembershipShape
import ObjectArraySearchProbe
import NumberOrder

/-!
A name is present in the dense result of getOwnPropertyNames precisely
when the source has it directly. Every positive indexOf observation
also supplies the preceding failed strict comparisons, with a concrete
own data descriptor at every probed position.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Enumerate
open Values

def spelling (s : Text) : Value := .primitive (.text s)

theorem listed {o : Object} {s : Text} :
    spelling s ∈ stringsOf true o ↔ (o.own (.string s)).isSome = true := by
  constructor
  · intro hit
    obtain ⟨_,same,owns⟩ := selected_own hit
    cases same
    exact owns
  · intro owns
    have inside := (o.mem_ownKeys _).mpr owns
    unfold stringsOf
    generalize o.ownKeys = keys at inside ⊢
    induction keys with
    | nil => cases inside
    | cons k rest ih =>
      rw [List.filterMap_cons]
      cases inside with
      | head => exact .head _
      | tail _ later =>
        cases k with
        | symbol => exact ih later
        | string => exact .tail _ (ih later)

def FirstSpelling (s : Text) (xs : List Value) (n : Nat) : Prop :=
  n < xs.length ∧ element xs n = some (spelling s) ∧
  ∀ j, j < n → ∃ v, element xs j = some v ∧ ArraySearch.equal .indexOf v (spelling s) = false

theorem first_spelling {xs : List Value} {s : Text} (present : spelling s ∈ xs) :
    ∃ n, FirstSpelling s xs n := by
  induction xs with
  | nil => cases present
  | cons v xs ih =>
    by_cases hit : v = spelling s
    · subst v
      exact ⟨0,Nat.zero_lt_succ _,rfl,by intro j lt; cases lt⟩
    have later : spelling s ∈ xs := by
      cases present with
      | head => exact False.elim (hit rfl)
      | tail _ tail => exact tail
    obtain ⟨n,lt,atKey,before⟩ := ih later
    refine ⟨n+1,Nat.succ_lt_succ lt,atKey,?_⟩
    intro j bound
    cases j with
    | zero =>
      refine ⟨v,rfl,?_⟩
      cases v with
      | primitive p => cases p <;> exact decide_eq_false hit
      | _ => exact decide_eq_false hit
    | succ j => exact before j (Nat.lt_of_succ_lt_succ bound)

theorem above_failure {n : Nat} (lt : n < Arrays.maxLength) :
    (Number.ofNat n).gt (Number.ofInt (-1)) = true := by
  change (Number.ofInt (.ofNat n)).gt (Number.ofInt (-1)) = true
  have bound : (Int.ofNat n).natAbs ≤ 2^53 := Nat.le_trans (Nat.le_of_lt lt) (by decide)
  rw [Number.int_gt bound (by decide)]
  exact decide_eq_true (Int.lt_of_lt_of_le (show (-1 : Int) < 0 by decide) (Int.natCast_nonneg _))

def ContainsAt (array : Object) (s : Text) (n : Nat) : Prop :=
  array.own (Assign.indexKey n) = some (.fresh (spelling s)) ∧
  (Number.ofNat n).gt (Number.ofInt (-1)) = true ∧
  ∀ j, j < n → ∃ v, array.own (Assign.indexKey j) = some (.fresh v) ∧
    ArraySearch.equal .indexOf v (spelling s) = false

variable {S : Type} {h t : Heap S} {f : Arrays.Factory S}
  {id : ObjectId} {o : Object} {s : Text}

theorem Created.present (made : Created f h (stringsOf true o) id t)
    (known : (o.own (.string s)).isSome = true) :
    ∃ array n, t.node id = some array ∧ n < (stringsOf true o).length ∧ ContainsAt array s n := by
  obtain ⟨n,small,selected,before⟩ := first_spelling (listed.mpr known)
  have limit := Nat.lt_of_lt_of_le small made.bounded
  obtain ⟨array,node,own⟩ := made.index n limit
  rw [selected] at own
  refine ⟨array,n,node,small,own,above_failure limit,?_⟩
  intro j prior
  obtain ⟨v,seen,no⟩ := before j prior
  obtain ⟨other,hit,atIndex⟩ := made.index j (Nat.lt_trans prior limit)
  rw [node] at hit
  cases hit
  rw [seen] at atIndex
  exact ⟨v,atIndex,no⟩

theorem names_created {i : ObjectId} (hit : h.node i = some o)
    (small : (stringsOf true o).length ≤ Arrays.maxLength)
    (factory : Arrays.Factory S) (call : Calls S) (box : Assign.Boxing S) :
    ∃ out j, Enumerates (ordinary factory call box) h .names (.object i) out ∧
      out.result = .normal j ∧ Created factory h (stringsOf true o) j out.heap := by
  obtain ⟨j,t,built⟩ := create_small factory h small
  refine ⟨⟨.normal j,t,effects true i o ++ [.array (stringsOf true o) j]⟩,j,
    run_iff.mp ?_,rfl,created built⟩
  rw [names hit,observed]
  change ((create factory h (stringsOf true o)).map _) = _
  rw [built]
  rfl

end JsProof.Objects.Enumerate
