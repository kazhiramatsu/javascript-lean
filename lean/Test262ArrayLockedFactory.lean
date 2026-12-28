import Test262ArrayLockedRead

/-!
The first factory invocation reads length. Each later invocation
creates an array with the same shape. Getter properties are installed
through Array exotic definition. No getter is called while writing an
absent index at or beyond the array length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

def slots (items : List (Option Datum)) := items.map (Option.map Value.primitive)

def Factory.size : Factory → Nat
  | .literal xs | .accessor xs _ => xs.length
  | .length n => n

def getSlot : Properties.Fields := {getter:=some (some 3)}

def Proposal.fields : Proposal → Properties.Fields
  | .generic => {}
  | .data v => {value:=some (.primitive v)}
  | .getter _ => {getter:=some (some 4)}

theorem Proposal.valid (p : Proposal) : p.fields.valid = true := by cases p <;> rfl

def Factory.good (f : Factory) : Bool :=
  decide (f.size ≤ maxLength) && match f with
    | .accessor xs _ => !xs.isEmpty
    | _ => true

def Factory.make : Factory → Option Object
  | .literal xs => Arrays.literal (some 1) (slots xs)
  | .length n => Arrays.construct (some 1) [.primitive (.number (.ofNat n))]
  | .accessor xs _ => do
    let o ← Arrays.literal (some 1) (slots xs)
    Arrays.element o xs.length true (indexKey 0) getSlot

inductive Made : Factory → Object → Prop where
  | literal :
      Arrays.literal (some 1) (slots xs) = some o → Made (.literal xs) o
  | length :
      Arrays.Constructs (some 1) [.primitive (.number (.ofNat n))] (some o) → Made (.length n) o
  | getter :
      Arrays.literal (some 1) (slots xs) = some o →
      Arrays.Element o xs.length true (indexKey 0) getSlot after → Made (.accessor xs v) after

theorem make_iff {f : Factory} {o : Object} : f.make = some o ↔ Made f o := by
  cases f with
  | length n =>
    constructor
    · exact fun ok => .length (Arrays.construct_iff.mp ok)
    · intro made;cases made with | length ok => exact ok.run
  | literal xs =>
    constructor
    · exact .literal
    · intro made;cases made with | literal ok => exact ok
  | accessor xs v =>
    constructor
    · intro ok
      obtain ⟨before,made,hit⟩ := unpack ok
      exact .getter made (Arrays.element_iff.mp hit)
    · intro made
      cases made with
      | getter first done => exact repack first (Arrays.element_iff.mpr done)

theorem prepared {xs : List (Option Datum)} (small : xs.length ≤ maxLength) :
    let o := Arrays.build (some 1) xs.length (slots xs)
    Arrays.literal (some 1) (slots xs) = some o ∧ Ready o xs.length := by
  have same : (slots xs).length = xs.length := List.length_map _
  refine ⟨?_,rfl,rfl,Outside.build _ (Nat.le_of_eq same) small⟩
  rw [Arrays.literal,same,ite_eq_left small]

theorem inside_changed {o t : Object} {n : Nat} (ready : Ready o n) (positive : 0 < n)
    (installed : Arrays.Element o n true (indexKey 0) getSlot t) : Ready t n := by
  obtain ⟨next,_,defined⟩ := installed
  rcases defined with ⟨_,rfl⟩|⟨i,idx,later,_⟩
  · refine ⟨ready.chain,?_,ready.outside.inside positive next⟩
    rw [Object.own_put_other _ (show lengthKey ≠ indexKey 0 from by decide)]
    exact ready.size
  · have zero : i = 0 := Option.some.inj (idx.symm.trans rfl)
    subst i
    exact False.elim (Nat.not_le_of_gt positive later)

theorem getter_installed {x : Option Datum} {xs : List (Option Datum)}
    (small : (x::xs).length ≤ maxLength) :
    let o := Arrays.build (some 1) (x::xs).length (slots (x::xs))
    ∃ t, Arrays.Element o (x::xs).length true (indexKey 0) getSlot t := by
  let o := Arrays.build (some 1) (x::xs).length (slots (x::xs))
  have fresh : o.own (indexKey 0) = (x.map Value.primitive).map Descriptor.fresh :=
    Arrays.build_slot _ _ (by rw [slots,List.length_map];exact small) (by decide)
  refine ⟨_,.accessor (some 3) none x.isSome x.isSome,?_,.inl ⟨?_,rfl⟩⟩
  · apply Properties.validate_iff.mp
    change Properties.validate o.extensible (o.own (indexKey 0)) _ = _
    rw [fresh]
    cases x <;> rfl
  · exact Bool.eq_false_iff.mpr (fun hit => by
      obtain ⟨i,e,less⟩ := Arrays.eligible_iff.mp hit
      have zero : i = 0 := Option.some.inj (e.symm.trans rfl)
      subst i
      cases less)

theorem constructed (f : Factory) (ok : f.good = true) :
    ∃ o, Made f o ∧ Ready o f.size := by
  obtain ⟨bound,good⟩ := Bool.and_eq_true_iff.mp ok
  have small : f.size ≤ maxLength := of_decide_eq_true bound
  cases f with
  | length n =>
    exact ⟨_,.length (.length (Arrays.asLength_natural small)),rfl,rfl,
      Outside.build _ (Nat.zero_le _) small⟩
  | literal xs =>
    obtain ⟨made,ready⟩ := prepared (xs:=xs) small
    exact ⟨_,.literal made,ready⟩
  | accessor xs v =>
    cases xs with
    | nil => cases good
    | cons x xs =>
      obtain ⟨made,ready⟩ := prepared (xs:=x::xs) small
      obtain ⟨after,changed⟩ := getter_installed (x:=x) (xs:=xs) small
      exact ⟨after,.getter made changed,inside_changed ready (Nat.succ_pos _) changed⟩
end JsProof.Test262.ArrayLocked
