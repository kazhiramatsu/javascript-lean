import Test262TypedSetSlotsRead
import Test262TypedSetTablesReady

/-!
Compose the three calls over one destination block. The two external
sources are projected separately since each is read just once. The third
view has a new identity and exactly the destination's current buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

def other : Element → Element
  | .bigInt64 => .bigUint64
  | .bigUint64 => .bigInt64
  | .uint8 => .int8
  | _ => .uint8

theorem other_big (e : Element) : big (other e) = big e := by cases e <;> rfl

def aliasing (b : Witness) : Witness :=
  {prefixView b 2 with view:={b.view with element:=other b.view.element,fixed:=some 2}}

variable {e c : Element} {f : Factory} {flags : Features} {le : Bool} {xs : Column}

theorem alias_pair (e : Element) (f : Factory) :
    Pair (aliasing (record 2 e f)) (record 2 e f) 2 2 := by
  refine TypedSetCopy.pair (show typedSrc ≠ targetId by decide) (fun _ => rfl)
    ?_ (TypedStaticStore.length (by decide) e f)
  cases e <;> rfl

def zeroes (k : Family) : Column :=
  List.replicate 2 (if k = .big then .big 0 else .number (.ofNat 0))

def Literal (xs : Column) := decide (xs.length = 2) && xs.all TypedSetTables.permitted
def Ready (xs : Column) (e : Element) :=
  xs.all (exactCell e) && xs.all (exactCell (other e))

theorem copied_values {a b : Witness} {h t : Bytes}
    (silent : Silent a b le h t xs.length 2)
    (cells : Contents a le h xs) (exact : xs.all (exactCell b.view.element) = true) :
    Contents b le t xs := by
  by_cases eq : a.view.element = b.view.element
  · have done := silent.bits eq
    intro j v hit
    have fit := TypedArrayIndex.in_range.mp ⟨_,hit⟩
    have wrote := done.lane le fit
    rw [Nat.zero_add] at wrote
    change (format b.view.element).decode ((TypedArrays.Transfer.lane b.view le j).read t) =
      .primitive v
    rw [wrote,← eq]
    exact cells _ _ hit
  have pending : TypedSetTables.Pending a b le h h 0 xs := by
    intro j v hit
    rw [Nat.zero_add,TypedSetTables.active_head]
    exact cells _ _ hit
  obtain ⟨_,computed,written⟩ := TypedSetTables.recoded exact pending 0
  have id := Option.some.inj (computed.symm.trans (silent.numeric eq))
  subst t
  intro j v hit
  have out := written.read hit
  rw [Nat.zero_add] at out
  exact out

structure External (xs : Column) (c e : Element) (f g : Factory) (le : Bool)
    (src old last : Bytes) : Prop where
  created : TypedSetTables.Initialized .factory xs c g le src
  original : Contents (fresh xs.length c g) le (merge src old) xs
  copied : Silent (fresh xs.length c g) (record 2 e f) le (merge src old) last xs.length 2
  read : Contents (record 2 e f) le last xs

theorem external (h : Literal xs = true) (exact : xs.all (exactCell c) = true)
    (to : xs.all (exactCell e) = true) (kind : big c = big e) {g : Factory}
    (choice : g ∈ factories .mutable flags) (le : Bool) (old : Bytes) :
    ∃ src last, External xs c e f g le src old last := by
  obtain ⟨len,values⟩ := Bool.and_eq_true_iff.mp h
  have fit : xs.length ≤ 2 := Nat.le_of_eq (of_decide_eq_true len)
  have valid : TypedSetTables.Supply.support .factory .mutable xs = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨Nat.le_trans fit (by decide),fun _ => rfl⟩,values⟩
  obtain ⟨src,correct⟩ := TypedSetTables.initialized (flags:=flags) valid exact choice le
  have cells : Contents (fresh xs.length c g) le (merge src old) xs :=
    TypedSetCopy.merge_source correct.exact
  have geometry : Pair (fresh xs.length c g) (record 2 e f) xs.length 2 :=
    TypedSetCopy.apart (Nat.le_trans fit (by decide)) (by decide)
  obtain ⟨_,did⟩ := silent geometry kind fit le (merge src old)
  exact ⟨_,_,correct,cells,did,copied_values did cells to⟩

inductive Additional (xs : Column) (e : Element) (f : Factory) (le : Bool) (old : Bytes) :
    Bool → Prop where
  | finish : Additional xs e f le old false
  | more : External xs (other e) e f .passthrough le src old later →
      Silent (aliasing (record 2 e f)) (record 2 e f) le later last 2 2 →
      Additional xs e f le old true

def Typed (p : Program) (e : Element) (f : Factory) :=
  ∀ le, ∃ src last, External p.values e e f f le src DataViews.zeros last ∧
    Additional p.values e f le last p.byte

theorem typed {p : Program} (h : Literal p.values = true) (ok : Ready p.values e = true)
    (choice : f ∈ factories .mutable flags) : Typed p e f := by
  obtain ⟨to,also⟩ := Bool.and_eq_true_iff.mp ok
  intro le
  obtain ⟨src,last,did⟩ := external (f:=f) h to to rfl choice le DataViews.zeros
  refine ⟨src,last,did,?_⟩
  cases p.byte with
  | false => exact .finish
  | true =>
    have direct : Factory.passthrough ∈ factories .mutable flags := .head _
    obtain ⟨_,later,moved⟩ := external (f:=f) h also to (other_big e) direct le last
    obtain ⟨_,out⟩ := silent (alias_pair e f) (other_big e) (Nat.le_refl 2) le later
    exact .more moved out
end JsProof.Test262.TypedSetSlots
