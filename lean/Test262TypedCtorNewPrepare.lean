import Test262TypedCtorNewData
import Test262TypedSpeciesDestinationViews
import Test262TypedCtorProtoRun

/-!
Checked arguments are converted to helper requests. Arbitrary
factory and byte order are retained in the physical storage proof.
The zero case reduces symbolically for any length using the previously
proved write-and-read lemmas for each element format.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedSpeciesDestination (zero zero_filled)
open TypedArrayIndex (Filled fill exactCell)
open TypedArraySetup (Built)
open DataViews (Bytes zeros)

def Size.eval (e : Element) : Size → Nat
  | .bytes n => n
  | .units n => n * e.bytes

def Source.via : Source → Bool
  | .count _ => true
  | .list through _ => through
  | _ => false

def Source.shared : Source → Bool
  | .buffer b => b.shared
  | _ => false

def Source.aliases : Source → Bool
  | .buffer _ => true
  | _ => false

def Source.data : Source → Option Column
  | .record a b c => some [a,b,c]
  | .list _ xs => some xs
  | _ => none

def Source.countOf (e : Element) : Source → Nat
  | .buffer b => b.size.eval e / e.bytes
  | .count n => n
  | .record .. => 3
  | .list _ xs => xs.length
  | _ => 0

def Source.cells (e : Element) (x : Source) : Column :=
  x.data.getD (List.replicate (x.countOf e) (zero e))

def Source.sample (e : Element) (x : Source) : Sample :=
  ⟨if TypedArrays.Species.big e then .big else .numeric,x.via,x.shared,false,x.cells e⟩

theorem Source.length (x : Source) (e : Element) :
    (x.sample e).cells.length = x.countOf e := by
  cases x with
  | record | list => rfl
  | _ => exact List.length_replicate

def Source.input (e : Element) : Source → Bool
  | .buffer b => decide (b.size.eval e ≤ 4096 ∧ b.size.eval e % e.bytes = 0)
  | .list _ xs => decide (xs.length ≤ 4096)
  | .copy src _ => decide (TypedArrays.Species.big src = TypedArrays.Species.big e)
  | _ => true

def Source.valid (e : Element) (x : Source) :=
  ((x.sample e).request.ok e && x.input e) &&
    match x.data with
    | none => true
    | some xs => xs.all (exactCell e)

def Source.allocation (e : Element) (x : Source) : Prop :=
  match x with
  | .buffer b =>
      DataViews.toIndex (Number.ofNat (b.size.eval e)) = .ok (b.size.eval e) ∧
      b.size.eval e % e.bytes = 0 ∧ (x.countOf e)*e.bytes = b.size.eval e
  | .record a b c => Record a b c
  | .list _ xs => Dense xs
  | .copy src protect =>
      TypedCtorProto.NewSource src 0 ∧
      TypedArrays.Construction.Initialized e (.copy (TypedCtorProto.source src 0)) ⟨none,0⟩ ∧
      (protect = true →
        TypedArrays.Extensibility.prevent (donor src) ⟨true,false⟩ (view src) =
          some (.normal true,stopped src) ∧
        let (i,t) := (stopped src).allocate (fresh e)
        i ≠ targetId ∧
        Integrity.ordinary.extensible t i = some (.normal true,t) ∧
        Integrity.ordinary.extensible t targetId = some (.normal false,t))
  | _ => True

theorem Source.allocated {x : Source} {e : Element} (ok : x.input e = true) :
    x.allocation e := by
  cases x with
  | buffer b =>
    have size : b.size.eval e ≤ 4096 ∧ b.size.eval e % e.bytes = 0 := of_decide_eq_true ok
    refine ⟨DataViews.index_natural (Nat.le_trans size.1 (by decide)),size.2,?_⟩
    have div := Nat.div_add_mod (b.size.eval e) e.bytes
    rw [size.2,Nat.add_zero,Nat.mul_comm] at div
    exact div
  | list _ xs => exact dense xs (of_decide_eq_true ok)
  | record => exact record_reads _ _ _
  | copy src p =>
    have ready := TypedCtorProto.source_ready src 0
    exact ⟨ready,.copied ready.2 (of_decide_eq_true ok),fun _ =>
      ⟨(closed src).1,fresh_after_closed src e⟩⟩
  | _ => trivial

def options (via : Bool) (flags : Features) :=
  if via then flags.factories else flags.direct

theorem options_match (x : Source) (e : Element) (flags : Features)
    (off : x.via = true → flags.immutable = false) :
    (x.sample e).options flags = options x.via flags := by
  change (if x.via then TypedArraySetup.factories .mutable flags else flags.direct) = _
  cases h : x.via with
  | false => rfl
  | true =>
    obtain ⟨it,resize,imm⟩ := flags
    have no : imm = false := off h
    cases no
    cases it <;> cases resize <;> rfl

theorem Source.stored {e : Element} {x : Source} (ok : x.valid e = true) (f : Factory) (le : Bool) :
    ∃ mem, Filled ((x.sample e).record e f) le 0 (x.cells e) zeros mem := by
  have valid := (Bool.and_eq_true_iff.mp ok).2
  rw [Source.cells]
  cases used : x.data with
  | none =>
    exact ⟨_,zero_filled _ _ _ _⟩
  | some xs =>
    rw [used] at valid
    exact fill valid le 0 zeros

structure Made (x : Source) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) : Prop where
  setup : x.allocation e
  physical : Prepared (x.sample e) e f le mem
  ordinary : Projected e ((x.sample e).snapshot e f le mem)

theorem made {x : Source} {e : Element} {f : Factory} {flags : Features}
    (ok : x.valid e = true) (off : x.via = true → flags.immutable = false)
    (selected : f ∈ options x.via flags) (le : Bool) : ∃ mem, Made x e f le mem := by
  rw [← options_match x e flags off] at selected
  obtain ⟨request,legal⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨mem,written⟩ := Source.stored ok f le
  refine ⟨mem,Source.allocated legal,⟨TypedArraySetup.built request (TypedArrayIndex.chosen selected),
    TypedArrayIndex.length request f,written,?_,?_⟩,projected _ _ rfl⟩
  · intro bad;cases bad
  · intro shared
    cases x <;> first | exact ⟨rfl,rfl⟩ | cases shared
end JsProof.Test262.TypedCtorNew
