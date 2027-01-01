import FlowContract

/-!
Facts about the initial realm. Built-ins follow declarations, so adding a
native method never changes the address of an existing user function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)

variable {m : Module} {h : Heap} {i : Nat} {o : Object}

theorem heap_valid_of_lt (lt : i < h.nodes.length) : h.Valid (some i) := by
  suffices ∀ (ns : List Object) (j : Nat), j < ns.length →
      (⟨ns,h.extra⟩ : Heap).Valid (some j) from this _ i lt
  intro ns
  induction ns with
  | nil => intro j bad; exact False.elim (Nat.not_lt_zero j bad)
  | cons a ns ih =>
    intro j small
    cases j with
    | zero => exact ⟨a,rfl⟩
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ small)

namespace Module

theorem past {α : Type} (xs : List α) (k : Nat) (le : xs.length ≤ k) :
    entryAt xs k = none := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ le)
    | succ k => exact ih k (Nat.le_of_succ_le_succ le)

theorem past_functions (large : m.length < i) : functionAt m i = none := by
  cases i with
  | zero => rfl
  | succ j => exact past m j (Nat.le_of_lt_succ large)

theorem native_end (m : Module) :
    m.length + 1 + nativeTable.length ≤ arrayProto m := by
  rw [Nat.add_right_comm]
  exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem past_builtins (large : arrayProto m ≤ i) : callableAt m i = none := by
  have endAt := Nat.le_trans (native_end m) large
  have low : m.length + 1 ≤ i :=
    Nat.le_trans (Nat.le_add_right (m.length + 1) nativeTable.length) endAt
  have after : nativeTable.length ≤ i - (m.length + 1) := by
    exact (Nat.le_sub_iff_add_le low).mpr (by rw [Nat.add_comm]; exact endAt)
  rw [callableAt,past_functions low,nativeAt,ite_eq_right (Nat.not_le_of_gt low),
    past nativeTable _ after]
  rfl

private theorem mapped {α β : Type} {p : α} {n : Nat} {xs : List α} (f : α → β)
    (ys : List β) (hit : entryAt xs n = some p) :
    entryAt (xs.map f ++ ys) n = some (f p) := by
  induction xs generalizing n with
  | nil => cases hit
  | cons a xs ih =>
    cases n with
    | zero => cases hit; rfl
    | succ n => exact ih hit

theorem native_hit {offset : Nat} {p : String × Native} (m : Module)
    (hit : entryAt nativeTable offset = some p) :
    functionAt m (builtin m offset) = none ∧ nativeAt m (builtin m offset) = some p := by
  have low : m.length < builtin m offset := Nat.le_add_right (m.length + 1) offset
  refine ⟨past_functions low,?_⟩
  rw [nativeAt,ite_eq_right (Nat.not_le_of_gt low),builtin,Nat.add_sub_cancel_left,hit]

theorem builtin_hit {offset : Nat} {p : String × Objects.ArrayCallback.Method}
    (m : Module) (hit : entryAt methodTable offset = some p) :
    functionAt m (builtin m offset) = none ∧ nativeAt m (builtin m offset) = some (asNative p) :=
  native_hit m (mapped asNative functionTable hit)

theorem sequence_length (f : Nat → Object) (i n : Nat) :
    (sequence f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i+1))

theorem sequence_member {f : Nat → Object} {n : Nat} (mem : o ∈ sequence f i n) :
    ∃ j, j < i + n ∧ o = f j := by
  induction n generalizing i with
  | zero => cases mem
  | succ n ih =>
    cases mem with
    | head => exact ⟨i,Nat.lt_succ_of_le (Nat.le_add_right _ _),rfl⟩
    | tail _ rest =>
      obtain ⟨j,lt,eq⟩ := ih rest
      rw [Nat.succ_add] at lt
      exact ⟨j,lt,eq⟩

theorem registry_length (m : Module) :
    (registry m).length + 1 = arrayProto m := by
  rw [registry,List.length_append,List.length_append,sequence_length,
    List.length_replicate,sequence_length]
  rfl

theorem initial_length (m : Module) :
    (initial m).heap.nodes.length = arrayProto m + 1 := by
  change (({} : Object) :: (registry m ++ [arrayObject m])).length = _
  rw [List.length_cons, List.length_append, List.length_singleton, registry_length]

theorem initial_array (m : Module) :
    (initial m).heap.node (arrayProto m) = some (arrayObject m) := by
  let pre : Heap := { extra := {arrays := [arrayProto m]}, nodes :=
    ({} : Object) :: registry m }
  have same : (pre.allocate (arrayObject m)).1 = arrayProto m := registry_length m
  rw [← same]
  exact Objects.Heap.node_allocate pre (arrayObject m)

private def good : Key → Bool
  | .string s => (Values.Datum.text s).wellFormed
  | .symbol _ => true

private theorem key_ok {k : Key} (yes : good k = true) : k.Valid := by
  cases k with
  | symbol _ => trivial
  | string s => exact (Values.Datum.wellFormed_iff (.text s)).mp yes

private theorem listed {α : Type} {xs : List α} {x : α} {f : α → Bool}
    (mem : x ∈ xs) (all : xs.all f = true) : f x = true := by
  induction mem with
  | head => exact (Bool.and_eq_true _ _ |>.mp all).1
  | tail _ _ ih => exact ih ((Bool.and_eq_true _ _ |>.mp all).2)

theorem prototype_unique (m : Module) : (arrayObject m).Unique := by
  change (arrayObject []).creationOrder.Nodup
  decide

theorem prototype_fits (m : Module) : Objects.Arrays.Fits (arrayObject m) 0 := by
  intro k j d own index
  have mem := ((arrayObject m).mem_creationOrder k).mpr (by rw [own]; rfl)
  have no := listed (f := fun q => q.arrayIndex.isNone) mem (by rfl)
  rw [index] at no
  cases no

private theorem method_address {p : Key × Descriptor} {start : Nat}
    {xs : List (String × Objects.ArrayCallback.Method)}
    (mem : p ∈ methodFields start xs) :
    ∃ i, p.2 = .data (.object i) true false true ∧ i < start + xs.length := by
  induction xs generalizing start with
  | nil => cases mem
  | cons hd tail ih =>
    cases mem with
    | head => exact ⟨_,rfl,Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
    | tail _ rest =>
      obtain ⟨j,eq,lt⟩ := ih rest
      rw [Nat.succ_add] at lt
      exact ⟨j,eq,lt⟩

private theorem exposed {xs : List (Key × Descriptor)} {p : Key × Descriptor}
    (mem : p ∈ xs) : p.1 ∈ xs.map Prod.fst := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem prototype_fields (m : Module) (k : Key) (d : Descriptor)
    (mem : (k,d) ∈ (arrayObject m).properties) :
    k.Valid ∧ validDescriptor m (initial m).heap d := by
  have named : k ∈ (arrayObject m).creationOrder := exposed mem
  refine ⟨key_ok (listed named (by rfl)),?_⟩
  cases mem with
  | head => trivial
  | tail _ rest =>
    obtain ⟨j,eq,lt⟩ := method_address rest
    change d = _ at eq
    rw [eq]
    apply heap_valid_of_lt
    rw [initial_length]
    apply Nat.lt_succ_of_lt
    exact Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.add_le_add_left
      (show methodTable.length ≤ nativeTable.length from by decide) _) (native_end m))

/-- The new constructor and prototype nodes have only data properties.
A constructor points forwards to a prototype and its prototype points
backwards to the constructor. Neither edge is a prototype-chain edge. -/
theorem initial_member (mem : o ∈ (initial m).heap.nodes) :
    o = {} ∨ (o.prototype = some 0 ∧ o.Unique ∧
      ∀ k d, (k,d) ∈ o.properties → k.Valid ∧ validDescriptor m (initial m).heap d) := by
  cases mem with
  | head => exact .inl rfl
  | tail _ tail =>
    right
    rcases List.mem_append.mp tail with hit | hit
    · rcases List.mem_append.mp hit with first | last
      · rcases List.mem_append.mp first with fs | native
        · obtain ⟨j,lt,rfl⟩ := sequence_member fs
          refine ⟨rfl,?_,?_⟩
          · change [key "prototype"].Nodup
            decide
          · intro k d pair
            cases List.mem_singleton.mp pair
            refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
            rw [initial_length]
            rw [prototypeBase,Nat.succ_add] at lt
            exact Nat.lt_succ_of_lt lt
        · cases (List.mem_replicate.mp native).2
          exact ⟨rfl,List.nodup_nil,fun _ _ h => by cases h⟩
      · obtain ⟨j,lt,rfl⟩ := sequence_member last
        refine ⟨rfl,?_,?_⟩
        · change [key "constructor"].Nodup
          decide
        · intro k d pair
          cases List.mem_singleton.mp pair
          refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
          rw [initial_length]
          rw [Nat.add_comm 1] at lt
          exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le lt
            (Nat.le_trans (Nat.le_add_right _ nativeTable.length) (native_end m)))
    · cases List.mem_singleton.mp hit
      exact ⟨rfl,prototype_unique m,prototype_fields m⟩

end Module
end JsProof.Flow
