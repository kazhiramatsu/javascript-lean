import Test262TypedArrayIndexKey
import Test262TypedArrayIndexValid
import Test262TypedArrayResizeBytes

/-! TypedArrayGetElement and the numeric descriptor of §10.4.5.2.
The witness describes the view at the instant of the operation.
Only valid indices can inspect a byte range. All element types,
including BigInt and Uint8Clamped, have defined readback values. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects TypedArrays DataViews
open Values (Number)

structure Snapshot where
  record : Witness
  little : Bool
  bytes : Bytes

def Snapshot.span (a : Snapshot) (i : Nat) : Span :=
  let v := a.record.view
  ⟨v.buffer,v.offset + i*v.element.bytes,v.element.bytes,a.little⟩

def Snapshot.value (a : Snapshot) (i : Nat) : Objects.Value :=
  (TypedArrayResize.format a.record.view.element).decode ((a.span i).read a.bytes)

def Snapshot.descriptor (a : Snapshot) (n : Number) : Option Descriptor :=
  match locate a.record n with
  | .hit i => some (.fresh (a.value i))
  | _ => none

variable {a : Snapshot} {n : Number} {i : Nat} {d : Descriptor}

theorem Snapshot.present (a : Snapshot) (i : Nat) : a.value i ≠ .undef := by
  unfold Snapshot.value
  cases a.record.view.element <;> intro bad <;> cases bad

theorem Snapshot.inside (ok : Valid a.record n i) :
    ∃ size, a.record.capacity = .live size ∧
      (a.span i).start + (a.span i).width ≤ size := by
  obtain ⟨size,live,_,fits⟩ := ok.fits
  rw [Nat.succ_mul,← Nat.add_assoc] at fits
  exact ⟨size,live,fits⟩

theorem descriptor_iff :
    a.descriptor n = some d ↔ ∃ i, Valid a.record n i ∧ d = .fresh (a.value i) := by
  constructor
  · intro found
    unfold Snapshot.descriptor at found
    cases state : locate a.record n <;> rw [state] at found <;> try cases found
    exact ⟨_,valid_iff.mp state,rfl⟩
  · rintro ⟨i,ok,rfl⟩
    rw [Snapshot.descriptor,ok.run]

theorem absent_iff :
    a.descriptor n = none ↔ ∀ i, ¬Valid a.record n i := by
  constructor
  · intro missing i ok
    rw [Snapshot.descriptor,ok.run] at missing
    cases missing
  · intro absent
    cases got : a.descriptor n with
    | none => rfl
    | some d =>
      obtain ⟨i,ok,_⟩ := descriptor_iff.mp got
      exact False.elim (absent i ok)

theorem Snapshot.detached (a : Snapshot) (off : a.record.capacity = .detached) (n : Number) :
    a.descriptor n = none := by rw [Snapshot.descriptor,locate,off]

theorem Snapshot.minus (a : Snapshot) : a.descriptor .negZero = none :=
  absent_iff.mpr (fun _ ok => ok.sign rfl)

variable {S : Type}

def inspect (a : Snapshot) (h : Heap S) (key : Key) : Option (Option Descriptor) := do
  match ← route key with
  | .numeric index => return a.descriptor index
  | .ordinary => return (← h.node a.record.id).own key

inductive Own (a : Snapshot) (h : Heap S) (key : Key) : Option Descriptor → Prop where
  | ordinary : Classified key .ordinary → h.node a.record.id = some o →
      Own a h key (o.own key)
  | numeric {n : Number} : Classified key (.numeric n) → Own a h key (a.descriptor n)

theorem own_iff {h : Heap S} {found : Option Descriptor} :
    inspect a h key = some found ↔ Own a h key found := by
  constructor
  · intro yes
    obtain ⟨kind,seen,rest⟩ := Assign.bind_some_iff.mp yes
    cases kind with
    | ordinary =>
      obtain ⟨obj,got,last⟩ := Assign.bind_some_iff.mp rest
      cases last;exact .ordinary (classified_iff.mp seen) got
    | numeric => cases rest;exact .numeric (classified_iff.mp seen)
  · intro ok
    cases ok with
    | ordinary tag got =>
      rw [inspect,tag.run]
      dsimp only [Bind.bind,Option.bind]
      rw [got];rfl
    | numeric tag => rw [inspect,tag.run];rfl

end JsProof.Test262.TypedArrayIndex
