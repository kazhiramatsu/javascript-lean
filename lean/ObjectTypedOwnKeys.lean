import ObjectTypedArray
import ObjectArrayIndex

/-!
ECMA-262 (2025) §10.4.5.8 TypedArray [[OwnPropertyKeys]].
Take one capacity snapshot. The index interval remains compressed until
the client asks for a concrete list. Ordinary properties use the existing
stable creation order, including non-enumerable names. They are kept
when the view is out of bounds or detached.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Keys
open Values

open Assign (indexKey)

structure Plan where
  count : Nat
  extra : List Key

def plan (w : Witness) (o : Object) : Plan :=
  ⟨w.length.getD 0,o.ownKeys⟩

def emit (first : Nat) : Nat → List Key → List Key
  | 0,tail => tail
  | n+1,tail => indexKey first :: emit (first+1) n tail

def Plan.expand (p : Plan) := emit 0 p.count p.extra

def position : List Key → Nat → Option Key
  | [],_ => none
  | k :: _,0 => some k
  | _ :: xs,i+1 => position xs i

def Plan.get (p : Plan) (i : Nat) :=
  if i < p.count then some (indexKey i) else position p.extra (i-p.count)

theorem inside {i n : Nat} (lt : i < n) (a : Nat) (tail : List Key) :
    position (emit a n tail) i = some (indexKey (a+i)) := by
  induction n generalizing i a with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [emit,position,ih (Nat.lt_of_succ_lt_succ lt),Nat.add_assoc,Nat.add_comm 1]

theorem outside {n i : Nat} (ge : n ≤ i) (a : Nat) (tail : List Key) :
    position (emit a n tail) i = position tail (i-n) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => cases ge
    | succ i =>
      rw [Nat.succ_sub_succ]
      exact ih (Nat.le_of_succ_le_succ ge) (a+1)

theorem Plan.project (p : Plan) (i : Nat) : position p.expand i = p.get i := by
  unfold Plan.get Plan.expand
  split
  next lt => rw [inside lt,Nat.zero_add]
  next ge => exact outside (Nat.le_of_not_lt ge) _ _

theorem extent (a n : Nat) (tail : List Key) : (emit a n tail).length = n+tail.length := by
  induction n generalizing a with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih => rw [emit,List.length_cons,ih,Nat.succ_add]

variable {w : Witness} {n : Nat} {o : Object}

theorem active (size : w.length = some n) : plan w o = ⟨n,o.ownKeys⟩ := by
  rw [plan,size];rfl

theorem invalid (bad : w.outOfBounds = true) : (plan w o).expand = o.ownKeys := by
  rw [plan,(out_of_bounds bad).1];rfl

theorem detached (w : Witness) (o : Object) :
    (plan {w with capacity := .detached} o).expand = o.ownKeys := invalid rfl

-- Ordinary typed-array properties are installed via the non-numeric
-- path. In particular none of them are ordinary array indices.
def Ordinary (o : Object) := ∀ k ∈ o.creationOrder, k.arrayIndex = none

theorem Ordinary.names (ok : Ordinary o) (k : Key) (mem : k ∈ o.ownKeys) :
    k.arrayIndex = none :=
  ok _ ((o.mem_creationOrder k).mpr ((o.mem_ownKeys k).mp mem))

def strings (xs : List Key) := xs.filter fun k => decide (k.rank = 4294967295)
def symbols (xs : List Key) := xs.filter fun k => decide (k.rank = 4294967296)

theorem ranks {k : Key} (ok : k.arrayIndex = none) :
    k.rank = 4294967295 ∨ k.rank = 4294967296 := by
  cases k with
  | string s => left;rw [Key.rank,ok];rfl
  | symbol i => exact .inr rfl

theorem no_strings {xs : List Key} (high : ∀ k ∈ xs, 4294967296 ≤ k.rank) :
    strings xs = [] := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    have gt : k.rank ≠ 4294967295 := Nat.ne_of_gt (high k (.head _))
    change List.filter _ (k::xs) = _
    rw [List.filter_cons,decide_eq_false gt]
    exact ih (fun j mem => high j (.tail _ mem))

theorem ordered {xs : List Key}
    (sorted : xs.Pairwise (fun a b => a.rank ≤ b.rank))
    (safe : ∀ k ∈ xs, k.arrayIndex = none) :
    xs = strings xs ++ symbols xs := by
  induction sorted with
  | nil => rfl
  | @cons k xs follows _ ih =>
    have tail := ih (fun j mem => safe j (.tail k mem))
    rcases ranks (safe k (.head _)) with lo | hi
    · unfold strings symbols at *
      rw [List.filter_cons,List.filter_cons,lo]
      exact congrArg (List.cons k) tail
    · rw [hi] at follows
      have none := no_strings follows
      rw [none,List.nil_append] at tail
      unfold strings symbols at *
      rw [List.filter_cons,List.filter_cons,hi,none]
      exact congrArg (List.cons k) tail

theorem own_order (ok : Ordinary o) :
    o.ownKeys = strings o.creationOrder ++ symbols o.creationOrder := by
  have seq := ordered o.ownKeys_sorted ok.names
  unfold strings symbols at seq ⊢
  rw [o.ownKeys_stable,o.ownKeys_stable] at seq
  exact seq

theorem enumerate (ok : Ordinary o) (w : Witness) :
    (plan w o).expand = emit 0 (w.length.getD 0)
      (strings o.creationOrder ++ symbols o.creationOrder) := by
  rw [← own_order ok]
  rfl


theorem earlier (ok : Ordinary o) {i a : Nat} (lt : i < a)
    (small : a+n ≤ Arrays.maxLength) :
    indexKey i ∉ emit a n o.ownKeys := by
  induction n generalizing a with
  | zero =>
    intro mem
    have yes := ok.names _ mem
    have hit := Arrays.indexKey_parses (Nat.lt_of_lt_of_le lt small)
    cases yes.symm.trans hit
  | succ n ih =>
    have within : a < Arrays.maxLength := Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.succ_pos n)) small
    intro mem
    rw [emit,List.mem_cons] at mem
    rcases mem with equal | rest
    · exact Nat.ne_of_lt lt (Arrays.indexKey_injective (Nat.lt_trans lt within) within equal)
    · rw [Nat.add_comm n 1,← Nat.add_assoc] at small
      exact ih (Nat.lt_succ_of_lt lt) small rest

theorem unique_from (ok : Ordinary o) (unique : o.Unique) {a : Nat}
    (small : a+n ≤ Arrays.maxLength) : (emit a n o.ownKeys).Nodup := by
  induction n generalizing a with
  | zero => exact Object.ownKeys_unique unique
  | succ n ih =>
    rw [Nat.add_comm n 1,← Nat.add_assoc] at small
    exact List.nodup_cons.mpr ⟨earlier ok (Nat.lt_succ_self a) small,ih small⟩

theorem distinct (ok : Ordinary o) (unique : o.Unique)
    (small : (plan w o).count ≤ Arrays.maxLength) : (plan w o).expand.Nodup :=
  unique_from ok unique (by rw [Nat.zero_add];exact small)

theorem prefix_count (ok : Ordinary o) (w : Witness) :
    (plan w o).expand.length =
      w.length.getD 0 + (strings o.creationOrder ++ symbols o.creationOrder).length := by
  rw [enumerate ok,extent]

end JsProof.Objects.TypedArrays.Keys
