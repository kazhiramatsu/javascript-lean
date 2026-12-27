import Test262TypedArrayIndexRead
import ObjectRules

/-! Integer-indexed [[HasProperty]] and [[Get]], §§10.4.5.3 and 5.
Canonical numeric keys never escape to a prototype. A noncanonical
key instead uses ordinary search with the original receiver, even for
detached views. Ordinary holder slots and bytes are separate projections. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Number)

variable {S : Type}

def select (a : Snapshot) (h : Heap S) (key : Key) (fuel : Nat) :
    Option (Option Found) := do
  match ← route key with
  | .numeric n => return (a.descriptor n).map (Found.mk a.record.id)
  | .ordinary => search h a.record.id key fuel

inductive Lookup (a : Snapshot) (h : Heap S) (key : Key) (fuel : Nat) : Option Found → Prop where
  | numeric {n : Number} : Classified key (.numeric n) →
      Lookup a h key fuel ((a.descriptor n).map (Found.mk a.record.id))
  | ordinary : Classified key .ordinary → Search h a.record.id key fuel hit →
      Lookup a h key fuel hit

def has (a : Snapshot) (h : Heap S) (key : Key) (fuel : Nat) :=
  (select a h key fuel).map Option.isSome

def fetch (call : Calls S) (a : Snapshot) (h : Heap S) (key : Key) (receiver : Objects.Value)
    (fuel : Nat) : Option (Outcome S Objects.Value) :=
  (select a h key fuel).map fun hit => readDescriptor call h receiver (hit.map Found.descriptor)

variable {a : Snapshot} {h : Heap S} {key : Key} {fuel : Nat} {hit : Option Found}
    {call : Calls S} {receiver : Objects.Value} {n : Number}

theorem lookup_iff : select a h key fuel = some hit ↔ Lookup a h key fuel hit := by
  constructor
  · intro yes
    obtain ⟨kind,found,rest⟩ := Assign.bind_some_iff.mp yes
    cases kind with
    | numeric => cases rest;exact .numeric (classified_iff.mp found)
    | ordinary => exact .ordinary (classified_iff.mp found) (search_iff.mpr rest)
  · intro ok
    cases ok with
    | numeric tag => rw [select,tag.run];rfl
    | ordinary tag trace => rw [select,tag.run];exact trace.run

theorem has_iff : has a h key fuel = some yes ↔
    ∃ entry, Lookup a h key fuel entry ∧ entry.isSome = yes := by
  rw [has]
  constructor
  · intro result
    cases found : select a h key fuel with
    | none => rw [found] at result;cases result
    | some entry =>
      rw [found] at result
      exact ⟨entry,lookup_iff.mp found,Option.some.inj result⟩
  · rintro ⟨entry,ok,rfl⟩;rw [lookup_iff.mpr ok];rfl

theorem fetch_iff : fetch call a h key receiver fuel = some result ↔
    ∃ entry, Lookup a h key fuel entry ∧ Read call h receiver (entry.map Found.descriptor) result := by
  rw [fetch]
  constructor
  · intro yes
    cases found : select a h key fuel with
    | none => rw [found] at yes;cases yes
    | some entry =>
      rw [found] at yes
      exact ⟨entry,lookup_iff.mp found,read_iff.mpr (Option.some.inj yes)⟩
  · rintro ⟨entry,ok,read⟩
    rw [lookup_iff.mpr ok];exact congrArg some (read_iff.mp read)

theorem ordinary_fetch (ordinary : Classified key .ordinary) :
    fetch call a h key receiver fuel = Objects.get call h a.record.id key receiver fuel := by
  rw [fetch,select,ordinary.run];rfl

theorem inherited {holder : ObjectId} {getter : ObjectId} {setter : Option ObjectId}
    {enumerable configurable : Bool} (ordinary : Classified key .ordinary)
    (found : Search h a.record.id key fuel
      (some ⟨holder,.accessor (some getter) setter enumerable configurable⟩))
    (call : Calls S) (this : Objects.Value) :
    has a h key fuel = some true ∧ fetch call a h key this fuel = some (call getter this [] h) :=
  ⟨has_iff.mpr ⟨_,.ordinary ordinary found,rfl⟩,
   fetch_iff.mpr ⟨_,.ordinary ordinary found,.getter⟩⟩

def Absent (a : Snapshot) (h : Heap S) (key : Key) (fuel : Nat) : Prop :=
  inspect a h key = some none ∧ has a h key fuel = some false ∧
    ∀ call this, fetch call a h key this fuel = some (.normal .undef,h)

theorem missing (tag : Classified key (.numeric n)) (noneHere : a.descriptor n = none)
    (h : Heap S) (fuel : Nat) : Absent a h key fuel := by
  have own : Own a h key none := noneHere ▸ Own.numeric tag
  have found := Lookup.numeric (a := a) (h := h) (fuel := fuel) tag
  rw [noneHere] at found
  exact ⟨own_iff.mpr own,has_iff.mpr ⟨_,found,rfl⟩,fun _ _ => fetch_iff.mpr ⟨_,found,.absent⟩⟩

theorem negative_zero_absent (a : Snapshot) (h : Heap S) (fuel : Nat) :
    Absent a h (.string minusZero) fuel := missing .minus a.minus h fuel

theorem detached_absent (tag : Classified key (.numeric n))
    (off : a.record.capacity = .detached) (h : Heap S) (fuel : Nat) :
    Absent a h key fuel := missing tag (a.detached off n) h fuel

theorem present (tag : Classified key (.numeric n)) (ok : Valid a.record n i)
    (h : Heap S) (fuel : Nat) :
    inspect a h key = some (some (.fresh (a.value i))) ∧ has a h key fuel = some true ∧
      ∀ call this, fetch call a h key this fuel = some (.normal (a.value i),h) := by
  have data : a.descriptor n = some (.fresh (a.value i)) := descriptor_iff.mpr ⟨i,ok,rfl⟩
  have own := Own.numeric (a := a) (h := h) tag
  have found := Lookup.numeric (a := a) (h := h) (fuel := fuel) tag
  rw [data] at own found
  exact ⟨own_iff.mpr own,has_iff.mpr ⟨_,found,rfl⟩,fun _ _ => fetch_iff.mpr ⟨_,found,.data⟩⟩

end JsProof.Test262.TypedArrayIndex
