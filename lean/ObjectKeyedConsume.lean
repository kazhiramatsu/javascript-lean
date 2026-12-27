import ObjectKeyedMethods

/-!
Constructor fast path for a finite immutable stream with pristine
built-in adders. Map entries must be objects, yet need not be arrays.
Index 0 is read before index 1 and a missing property is undefined.
These rules accept normal completion only. They cannot establish an
abrupt completion or an IteratorClose result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

open Assign (indexKey)

abbrev Read := ObjectId → Key → Option Value

def entry (read : Read) (kind : Kind) (item : Value) : Option Entry := do
  if kind.paired then
    let .object i := item | none
    let k ← read i (indexKey 0)
    let v ← read i (indexKey 1)
    return ⟨k,v⟩
  else return ⟨item,.undef⟩

inductive EntryOf (read : Read) (kind : Kind) : Value → Entry → Prop
  | single : kind.paired = false → EntryOf read kind item ⟨item,.undef⟩
  | pair : kind.paired = true → read i (indexKey 0) = some k →
      read i (indexKey 1) = some v → EntryOf read kind (.object i) ⟨k,v⟩

def consume (read : Read) (reg : Registered) (kind : Kind) (self : ObjectId)
    (xs : Table) : List Value → Option Table
  | [] => some xs
  | item::more => do
    let e ← entry read kind item
    let result ← run reg kind self xs (.store e.key e.value)
    let .normal (.object returned) := result.reply | none
    if returned = self then consume read reg kind self result.table more else none

inductive Consumes (read : Read) (reg : Registered) (kind : Kind) (self : ObjectId) :
    Table → List Value → Table → Prop
  | empty : Consumes read reg kind self xs [] xs
  | step : EntryOf read kind item e →
      Executes reg kind self xs (.store e.key e.value) ⟨.normal (.object self),t⟩ →
      Consumes read reg kind self t more ys →
      Consumes read reg kind self xs (item::more) ys

variable {read : Read} {reg : Registered} {kind : Kind} {self : ObjectId}
  {xs ys : Table} {item : Value} {e : Entry} {items : List Value}

theorem entry_iff : entry read kind item = some e ↔ EntryOf read kind item e := by
  constructor
  · intro ok
    unfold entry at ok
    cases paired : kind.paired with
    | false => rw [paired] at ok;cases ok;exact .single paired
    | true =>
      rw [paired] at ok
      cases item with
      | object id =>
        obtain ⟨_,first,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,second,done⟩ := Assign.bind_some_iff.mp ok
        cases done
        exact .pair paired first second
      | _ => cases ok
  · intro ok
    cases ok with
    | single no => unfold entry;rw [no];rfl
    | pair yes first second =>
      unfold entry;rw [yes]
      exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr ⟨_,second,rfl⟩⟩

theorem consume_iff :
    consume read reg kind self xs items = some ys ↔ Consumes read reg kind self xs items ys := by
  constructor
  · intro ok
    induction items generalizing xs with
    | nil => cases ok; exact .empty
    | cons item more ih =>
      obtain ⟨_,got,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨reply,z⟩,set,ok⟩ := Assign.bind_some_iff.mp ok
      cases reply with
      | normal ret =>
        cases ret with
        | object id =>
          change (if id = self then consume read reg kind self z more else none) = some ys at ok
          split at ok
          next eq =>
            cases eq
            exact .step (entry_iff.mp got) (run_iff.mp set) (ih ok)
          cases ok
        | _ => cases ok
      | _ => cases ok
  · intro ok
    induction ok with
    | empty => rfl
    | step got set _ more =>
      refine Assign.bind_some_iff.mpr ⟨_,entry_iff.mpr got,Assign.bind_some_iff.mpr
        ⟨_,run_iff.mpr set,?_⟩⟩
      dsimp only
      rw [ite_eq_left rfl]
      exact more

theorem Consumes.preserves (ok : Consumes read reg kind self xs items ys)
    (initial : Valid reg kind xs) : Valid reg kind ys := by
  induction ok with
  | empty => exact initial
  | step _ put _ ih => exact ih (put.preserves initial)

theorem Consumes.size_le (ok : Consumes read reg kind self xs items ys) :
    size ys ≤ size xs + items.length := by
  induction ok with
  | empty => exact Nat.le_refl _
  | @step item e xs t more ys _ put _ ih =>
    have step : size t ≤ size xs+1 := by
      cases put with
      | @stored _ key _ yes =>
        cases hit : lookup key xs with
        | none => exact Nat.le_of_eq (insert_counts hit _).1
        | some v =>
          rw [(existing_counts hit _).1]
          exact Nat.le_succ _
    exact Nat.le_trans ih (by
      rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
      exact Nat.add_le_add_right step _)

end JsProof.Objects.Keyed
