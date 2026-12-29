import ObjectArgumentList
import ObjectArrayDenseTrace

/-!
CreateListFromArrayLike on a dense ordinary array. The actual argument
list is recovered from the length and indexed [[Get]] operations.
The forwarding law quantifies over the called continuation and thisArg.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.FunctionDispatch.DenseApply
open Effects ArrayCallback
open ArrayCallback.Dense (base buffer data Suffix start)
variable {S : Type} {h : Heap S} {i k : ObjectId} {xs ys : List Value}
  {proto : Option ObjectId}

theorem positions (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) (rest : Suffix xs k ys) :
    PrefixReads (base call) i h k ys.length ys h := by
  induction ys generalizing k with
  | nil => exact .done
  | cons y ys ih =>
    obtain ⟨inside,hit,tail⟩ := rest.next
    have size : (xs.map some).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact bound
    have own : (buffer proto xs).own (Assign.indexKey k) = some (Descriptor.fresh y) := by
      rw [buffer,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le inside bound),hit]; rfl
    exact .next (data call node own).2 (ih tail)

theorem collected (call : Calls S) (node : h.node i = some (buffer proto xs))
    (bound : xs.length ≤ Arrays.maxLength) :
    Collected (base call) h i xs.length xs h := by
  have read := (data call node (key := Assign.lengthKey) (x := indexValue xs.length)
    (w := true) (e := false) (c := false) rfl).2
  exact ⟨xs.length,h,⟨_,h,ArraySearch.truncate (.ofNat xs.length),read,rfl,
    ArraySearch.length_nat (Nat.le_trans bound (by decide))⟩,
    Nat.le_refl _,positions call node bound (start xs)⟩

theorem forwarded (call : Calls S) (invoke : Invoke S) (arg : Value)
    {enabled : Heap S → ObjectId → Bool} {fn : ObjectId} (active : enabled h fn = true)
    (node : h.node i = some (buffer proto xs)) (bound : xs.length ≤ Arrays.maxLength) :
    run enabled (provide (base call) xs.length) invoke h arg (.apply (.object i))
      (.object fn) = invoke h fn arg xs := by
  rw [run,active,ite_eq_left rfl,forward,collect,collected_iff.mpr (collected call node bound)]
  rfl

/-- Overwrite the last dense element of a short array with no change
to its length or the attributes and order of the other entries. -/
theorem overwrite (proto : Option ObjectId) {xs : List Value} (small : xs.length < 4)
    (before after : Value) :
    let old := buffer proto (xs ++ [before])
    let key := Assign.indexKey xs.length
    old.own key = some (.fresh before) ∧
      old.put key (.fresh after) = buffer proto (xs ++ [after]) := by
  cases xs with
  | nil => constructor <;> rfl'
  | cons x xs =>
    cases xs with
    | nil => constructor <;> rfl'
    | cons y xs =>
      cases xs with
      | nil => constructor <;> rfl'
      | cons z xs =>
        cases xs with
        | nil => constructor <;> rfl'
        | cons a xs =>
          exact False.elim ((Nat.not_lt_of_ge (Nat.succ_le_succ
            (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))) small)

end JsProof.Objects.FunctionDispatch.DenseApply
