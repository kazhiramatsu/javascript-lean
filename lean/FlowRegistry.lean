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
  exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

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
  native_hit m (mapped asNative (functionTable ++
    ErrorKind.all.map (fun k => (k.label,Native.error k))) hit)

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
  simp only [registry,List.length_append,sequence_length,List.length_replicate,List.length_map]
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

/-- The native constructors and prototypes occupy two distinct contiguous
ranges. Each range starts with the corresponding Error object. -/
def beforeErrors (m : Module) : List Object :=
  {} :: (sequence functionObject (prototypeBase m) m.length ++
    List.replicate (methodTable.length + functionTable.length) {prototype := some 0})

def beforeErrorProtos (m : Module) : List Object :=
  beforeErrors m ++ ErrorKind.all.map (errorFunction m) ++ sequence Closure.prototype 1 m.length

theorem before_errors (m : Module) :
    (beforeErrors m).length = builtin m (methodTable.length + functionTable.length) := by
  rw [beforeErrors,List.length_cons,List.length_append,sequence_length,List.length_replicate,
    builtin,Nat.add_right_comm]

theorem before_error_protos (m : Module) :
    (beforeErrorProtos m).length = m.length + nativeTable.length + m.length + 1 := by
  rw [beforeErrorProtos,List.length_append,List.length_append,before_errors,
    List.length_map,sequence_length,builtin,Nat.add_right_comm m.length 1,
    Nat.add_right_comm _ 1,Nat.add_right_comm _ 1]
  rfl

private theorem following (xs ys : List Object) (i : Nat) (extra : Slots) :
    (⟨xs ++ ys,extra⟩ : Heap).node (xs.length + i) = entryAt ys i := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    induction ys generalizing i with
    | nil => rfl
    | cons o ys ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j
  | cons _ xs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

theorem initial_error_function (m : Module) (kind : ErrorKind) :
    (initial m).heap.node (errorId m kind) = some (errorFunction m kind) := by
  let rest := ErrorKind.all.map (errorFunction m) ++
    (sequence Closure.prototype 1 m.length ++ (ErrorKind.all.map (errorPrototype m) ++ [arrayObject m]))
  have layout : (initial m).heap.nodes = beforeErrors m ++ rest := by
    change ({} : Object) :: (registry m ++ [arrayObject m]) = _
    simp only [beforeErrors,registry,rest,List.cons_append,List.append_assoc]
  have pos : errorId m kind = (beforeErrors m).length + kind.offset := by
    rw [before_errors,errorId,builtin,builtin,Nat.add_assoc (m.length + 1)]
  generalize mem : (initial m).heap = h at layout ⊢
  cases h with
  | mk nodes extra =>
    change nodes = _ at layout
    rw [layout,pos,following]
    cases kind <;> rfl

theorem initial_error_prototype (m : Module) (kind : ErrorKind) :
    (initial m).heap.node (errorProto m kind) = some (errorPrototype m kind) := by
  let rest := ErrorKind.all.map (errorPrototype m) ++ [arrayObject m]
  have layout : (initial m).heap.nodes = beforeErrorProtos m ++ rest := by
    change ({} : Object) :: (registry m ++ [arrayObject m]) = _
    simp only [beforeErrorProtos,beforeErrors,registry,rest,List.cons_append,List.append_assoc]
  have pos : errorProto m kind = (beforeErrorProtos m).length + kind.offset := by
    rw [before_error_protos,errorProto]
  generalize mem : (initial m).heap = h at layout ⊢
  cases h with
  | mk nodes extra =>
    change nodes = _ at layout
    rw [layout,pos,following]
    cases kind <;> rfl

def InitialParent (m : Module) (o : Object) : Prop :=
  o.prototype = some 0 ∨
    ∃ i p, o.prototype = some i ∧ (initial m).heap.node i = some p ∧ p.prototype = some 0

theorem error_fields (m : Module) (kind : ErrorKind) :
    InitialParent m (errorFunction m kind) ∧ (errorFunction m kind).Unique ∧
      ∀ k d, (k,d) ∈ (errorFunction m kind).properties →
        k.Valid ∧ validDescriptor m (initial m).heap d := by
  refine ⟨?_,?_,?_⟩
  · cases kind <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl,initial_error_function m .base,rfl⟩
  · cases kind <;> first
      | change [key "prototype"].Nodup; decide
      | change [key "prototype",key "isError"].Nodup; decide
  · intro k d pair
    cases pair with
    | head => exact ⟨key_ok (by rfl),_,initial_error_prototype m kind⟩
    | tail _ mem =>
      split at mem
      · cases List.mem_singleton.mp mem
        refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
        rw [initial_length]
        apply Nat.lt_succ_of_le
        exact Nat.le_trans (Nat.add_le_add_left (show methodTable.length + 6 ≤ nativeTable.length
          from by decide) _) (native_end m)
      · cases mem

theorem error_proto_fields (m : Module) (kind : ErrorKind) :
    InitialParent m (errorPrototype m kind) ∧ (errorPrototype m kind).Unique ∧
      ∀ k d, (k,d) ∈ (errorPrototype m kind).properties →
        k.Valid ∧ validDescriptor m (initial m).heap d := by
  refine ⟨?_,?_,?_⟩
  · cases kind <;> first | exact .inl rfl | exact .inr ⟨_,_,rfl,initial_error_prototype m .base,rfl⟩
  · cases kind <;> first
      | change [key "constructor",key "name",key "message"].Nodup; decide
      | change [key "constructor",key "name",key "message",key "toString"].Nodup; decide
  · intro k d pair
    cases pair with
    | head => exact ⟨key_ok (by rfl),_,initial_error_function m kind⟩
    | tail _ mem =>
      cases mem with
      | head =>
        refine ⟨key_ok (by rfl),(Values.Datum.wellFormed_iff (.text _)).mp ?_⟩
        cases kind <;> rfl
      | tail _ rest =>
        cases rest with
        | head => exact ⟨key_ok (by rfl),(Values.Datum.wellFormed_iff (.text [])).mp rfl⟩
        | tail _ last =>
          split at last
          · cases List.mem_singleton.mp last
            refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
            rw [initial_length]
            apply Nat.lt_succ_of_le
            exact Nat.le_trans (Nat.add_le_add_left (show methodTable.length + 5 ≤ nativeTable.length
              from by decide) _) (native_end m)
          · cases last

private theorem from_map {f : ErrorKind → Object} {xs : List ErrorKind}
    (mem : o ∈ xs.map f) : ∃ kind, f kind = o := by
  induction xs with
  | nil => cases mem
  | cons k rest ih =>
    cases mem with
    | head => exact ⟨k,rfl⟩
    | tail _ next => exact ih next

theorem initial_member (mem : o ∈ (initial m).heap.nodes) :
    o = {} ∨ (InitialParent m o ∧ o.Unique ∧
      ∀ k d, (k,d) ∈ o.properties → k.Valid ∧ validDescriptor m (initial m).heap d) := by
  cases mem with
  | head => exact .inl rfl
  | tail _ tail =>
    right
    rcases List.mem_append.mp tail with hit | hit
    · rcases List.mem_append.mp hit with prior | protos
      · rcases List.mem_append.mp prior with first | last
        · rcases List.mem_append.mp first with funcs | error
          · rcases List.mem_append.mp funcs with fs | native
            · obtain ⟨j,lt,rfl⟩ := sequence_member fs
              refine ⟨.inl rfl,?_,?_⟩
              · change [key "prototype"].Nodup
                decide
              · intro k d pair
                cases List.mem_singleton.mp pair
                refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
                rw [initial_length]
                rw [prototypeBase,Nat.succ_add] at lt
                exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))
            · cases (List.mem_replicate.mp native).2
              exact ⟨.inl rfl,List.nodup_nil,fun _ _ h => by cases h⟩
          · obtain ⟨kind,rfl⟩ := from_map error
            exact error_fields m kind
        · obtain ⟨j,lt,rfl⟩ := sequence_member last
          refine ⟨.inl rfl,?_,?_⟩
          · change [key "constructor"].Nodup
            decide
          · intro k d pair
            cases List.mem_singleton.mp pair
            refine ⟨key_ok (by rfl),heap_valid_of_lt ?_⟩
            rw [initial_length]
            rw [Nat.add_comm 1] at lt
            exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le lt
              (Nat.le_trans (Nat.le_add_right _ nativeTable.length) (native_end m)))
      · obtain ⟨kind,rfl⟩ := from_map protos
        exact error_proto_fields m kind
    · cases List.mem_singleton.mp hit
      exact ⟨.inl rfl,prototype_unique m,prototype_fields m⟩

end Module
end JsProof.Flow
