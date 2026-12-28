import Test262DateOrderSetup

/-!
Read the final counter or the complete length and sequence of own
indexed properties. Resolve getTime once more in the final heap and
check the same receiver's internal slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateOrder
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open Values (Text)
open DateTable.Example (table)
open IntrinsicOwn (Reads HasSlot)
open GeneratorMeta (unpack guarded)

variable {h : Heap Nat} {i n : Nat} {k : Key} {d : Descriptor} {xs : List Text}
  {goal : Claim} {w : World Nat}

def slot (h : Heap Nat) (i : ObjectId) (k : Key) (d : Descriptor) :=
  decide (((h.node i).bind (·.own k)) = some d)

theorem slot_sound (ok : slot h i k d = true) : HasSlot h i k d := by
  have eq : (h.node i >>= (·.own k)) = some d := of_decide_eq_true ok
  exact unpack eq

def entries (h : Heap Nat) : Nat → List Text → Bool
  | _,[] => true
  | n,x::xs => slot h logId (Assign.indexKey n) (.fresh (.primitive (.text x))) &&
    entries h (n+1) xs

inductive Items (h : Heap Nat) : Nat → List Text → Prop where
  | done {n : Nat} : Items h n []
  | next {n : Nat} {xs : List Text} : Reads h logId (Assign.indexKey n) (.primitive (.text x)) →
      Items h (n+1) xs → Items h n (x::xs)

theorem items (ok : entries h n xs = true) : Items h n xs := by
  induction xs generalizing n with
  | nil => exact .done
  | cons x xs ih =>
    rw [entries,Bool.and_eq_true] at ok
    exact .next (HasSlot.read (slot_sound ok.1)) (ih ok.2)

def inspect (h : Heap Nat) : Claim → Bool
  | .count n => h.extra == n
  | .items xs => slot h logId Assign.lengthKey (Arrays.lengthDesc xs.length true) && entries h 0 xs

inductive Observed (h : Heap Nat) : Claim → Prop where
  | count {n : Nat} : h.extra = n → Observed h (.count n)
  | log {xs : List Text} : Reads h logId Assign.lengthKey (num xs.length) → Items h 0 xs → Observed h (.items xs)

theorem observed (ok : inspect h goal = true) : Observed h goal := by
  cases goal with
  | count => exact .count (Nat.eq_of_beq_eq_true ok)
  | items xs =>
    rw [inspect,Bool.and_eq_true] at ok
    exact .log (HasSlot.read (slot_sound ok.1)) (items ok.2)

def time (w : World Nat) :=
  decide (w.internal date = some .invalid) &&
  decide (w.heap.node date = some (DateRealm.plain table.realm)) &&
  slot w.heap table.realm.proto (key "getTime") (.data (.object (table.fn .getTime)) true false true)

theorem read_time (ok : time w = true) :
    DateRealm.Holds table.realm w date .invalid ∧ DateTable.Read table w date .getTime .invalid .invalid := by
  rw [time,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨value,node⟩,own⟩ := ok
  have obj : DateRealm.Holds table.realm w date .invalid :=
    ⟨of_decide_eq_true node,of_decide_eq_true value,trivial⟩
  obtain ⟨o,base,hit⟩ := slot_sound own
  have call := DateTable.Example.call .getTime rfl
  have read := same_heap (m := .getTime) (out := .invalid) obj.slot rfl
  exact ⟨obj,⟨⟨call,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own base hit),.data⟩⟩,
    read.1,read.2⟩⟩

end JsProof.Test262.DateOrder
