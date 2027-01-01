import JSourceIndexRoute

/-! Reconstruct the actual Test262 heap observations. At an indexed code
unit read the two Lean calculi can both derive a missing descriptor while
the pinned StringExotic model sees the required immutable element.
No bound-sized lists are built by kernel normalization. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


variable {p : Setup} {i : Nat} {s : Text}

theorem NumberInput.nonindex {name : Text}
    (miss : StringIndex.index (.string name) = none) :
    StringReplay.different name = true := by
  by_cases h : StringReplay.different name = true
  · exact h
  obtain ⟨x,le,rfl⟩ := (NumberInput.unchanged _).mp (Bool.eq_false_iff.mpr h)
  have small : x < Arrays.maxLength := Nat.lt_of_le_of_lt le (by decide)
  change StringIndex.index (Assign.indexKey x) = none at miss
  rw [StringIndex.index_of small] at miss
  contradiction

theorem IndexReport.other {name : Text} (s : Text) (safe : Text.Valid s)
    (valid : Text.Valid name) (miss : StringIndex.index (.string name) = none) :
    StringIndex.property s (.string name) = none ∧ StringReplay.Lookup s name none := by
  refine ⟨?_,StringReplay.absence safe valid (NumberInput.nonindex miss)⟩
  rw [StringIndex.property,miss]
  rfl

theorem IndexReport.ready (safe : Text.Valid s) (size : s.length ≤ Arrays.maxLength) :
    Created s := by
  apply created
  exact decide_eq_true ⟨size,(StringReplay.valid_iff s).mpr safe⟩

theorem IndexReport.loose (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) :
    ByteIndex.Indexed p i (ByteIndex.element p.text i) :=
  ByteIndex.indexed made small apart (rfl : Key.string (ByteIndex.digits i) = _)
    (fun call => ByteIndex.get made small apart call _)

theorem IndexReport.common (made : Created p.text) (small : i < 2147483648)
    (apart : ByteIndex.Unwritten p i) :
    ByteIndex.Matched p i (ByteIndex.element p.text i)
      (StringIndex.property p.text (Assign.indexKey i)) :=
  (IndexReport.loose made (Nat.lt_trans small (by decide)) apart).full
    ((NumberInput.arithmetic _).mpr small)

/-- Actual heap read versus both models at any unwritten large index.
A prototype-chain miss is observable as undefined. A present index
resolves to its own immutable code unit. -/
theorem IndexReport.long (made : Created p.text) (small : i < Arrays.maxLength)
    (large : 2147483648 < i) (apart : ByteIndex.Unwritten p i) :
    StringReplay.Lookup p.text (ByteIndex.digits i) none ∧
    ByteIndex.Indexed p i (ByteIndex.element p.text i) ∧
    (JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) =
      some (.primitive .undef) ↔ p.text.length ≤ i) := by
  have actual := IndexReport.loose made small apart
  refine ⟨IndexReport.lookup made.valid (NumberInput.valid _) (IndexReport.beyond _ large),
    actual,?_⟩
  rw [actual.actual,ByteIndex.element]
  split
  next hit => simp [Nat.not_le.mpr hit]
  next outside => simp [Nat.le_of_not_lt outside]

structure IndexReport.Missed (p : Setup) (i u : Nat) : Prop where
  made : Created p.text
  paired : StringReplay.Lookup p.text (ByteIndex.digits i) none
  descriptor : Probed p.text (ByteIndex.digits i) u
  observed : JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) =
    some (.primitive (.text [u]))
  get : ByteIndex.ReadAt p (ByteIndex.digits i) (.text [u])

theorem IndexReport.missed (made : Created p.text) (inside : i < p.text.length)
    (large : 2147483648 < i) (apart : ByteIndex.Unwritten p i) :
    IndexReport.Missed p i p.text[i] := by
  have small := Nat.lt_of_lt_of_le inside made.size
  obtain ⟨both,index,_⟩ := IndexReport.long made small large apart
  refine ⟨made,both,index.present inside,?_,fun call => ?_⟩
  · rw [index.actual,ByteIndex.element,dite_eq_left inside]
  · have got := ByteIndex.get made small apart call (receiver p.text p.construct)
    rw [ByteIndex.element,dite_eq_left inside] at got
    exact got

def IndexReport.fill (n u : Nat) : Setup := ⟨true,List.replicate n u,none⟩

theorem IndexReport.first {u : Nat} (unit : u < 65536) (small : i < Arrays.maxLength)
    (large : 2147483648 < i) :
    IndexReport.Missed (IndexReport.fill (i+1) u) i u ∧
    ∀ p : Setup, Created p.text → ByteIndex.Unwritten p i → p.text.length < i+1 →
      StringReplay.Lookup p.text (ByteIndex.digits i) none ∧
      JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) = some (.primitive .undef) := by
  constructor
  · let box := IndexReport.fill (i+1) u
    have length : box.text.length = i+1 := List.length_replicate
    have valid : Text.Valid box.text := by
      intro x member
      have eq : x = u := List.eq_of_mem_replicate member
      exact eq.symm ▸ unit
    have made := IndexReport.ready valid (length.symm ▸ small)
    have hit : i < box.text.length := by rw [length]; omega
    have diff := IndexReport.missed (p := box) made hit large
      (by intro _ _ impossible; contradiction)
    have eq : box.text[i] = u := List.getElem_replicate hit
    rw [eq] at diff
    exact diff
  · intro p made apart shorter
    obtain ⟨both,_,absent⟩ := IndexReport.long made small large apart
    exact ⟨both,absent.mpr (by omega)⟩
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.nonindex
#print axioms JsProof.JSCert.Source.IndexReport.other
#print axioms JsProof.JSCert.Source.IndexReport.ready
#print axioms JsProof.JSCert.Source.IndexReport.loose
#print axioms JsProof.JSCert.Source.IndexReport.common
#print axioms JsProof.JSCert.Source.IndexReport.long
#print axioms JsProof.JSCert.Source.IndexReport.missed
#print axioms JsProof.JSCert.Source.IndexReport.first
