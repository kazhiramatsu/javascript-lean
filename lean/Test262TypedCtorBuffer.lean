import Test262TypedCtorBufferRead
import Test262TypedCtorBufferRun

/-!
All callbacks run in harness order, including every factory for
unfiltered multiByte-element calls. Their factory parameter is unused. Host
runs on those paths establish absence of transferToImmutable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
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

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

def multiByte (half : Bool) : List Element :=
  TypedArrayFamily.floats half ++ [.int32,.int16,.uint32,.uint16]

def Program.roster (p : Program) (half : Bool) :=
  if p.wide then multiByte half else p.family.elements half

theorem wide_subset {e : Element} {half : Bool} (mem : e ∈ multiByte half) : e ∈ multiByte true := by
  cases half with
  | true => exact mem
  | false =>
    change e ∈ [.float64,.float32,.int32,.int16,.uint32,.uint16] at mem
    cases mem with
    | head => exact .head _
    | tail _ mem =>
      cases mem with
      | head => exact .tail _ (.head _)
      | tail _ mem => exact .tail _ (.tail _ (.tail _ mem))

theorem roster_subset {p : Program} {e : Element} {half : Bool} (mem : e ∈ p.roster half) :
    e ∈ p.roster true := by
  rw [Program.roster] at mem ⊢
  by_cases selected : p.wide = true
  · rw [ite_eq_left selected] at mem ⊢
    exact wide_subset mem
  · rw [ite_eq_right selected] at mem ⊢
    exact (p.family.admitted e true).mpr ⟨((p.family.admitted e half).mp mem).1,.inl rfl⟩

structure Visit (host : Bool) (p : Program) (e : Element) : Prop where
  bound : TypedCtorProto.RealmReady e
  observed : Performed host e p.body

inductive Factories (host : Bool) (p : Program) (half : Bool) : List Factory → Prop where
  | done : Factories host p half []
  | next : Visits (Visit host p) (p.roster half) →
      Factories host p half fs → Factories host p half (f::fs)

def check (host : Bool) (p : Program) :=
  (p.roster true).all (p.body.verify host)

def Passed (host : Bool) (p : Program) : Prop :=
  ∀ (flags : Features), (p.wide = true → flags.immutable = false) →
    ∀ half, Factories host p half (TypedCtorNew.options p.wide flags)

theorem verified {host : Bool} {p : Program} : check host p = true ↔ Passed host p := by
  rw [check,Values.checked_all]
  constructor
  · intro checked flags _ half
    have every : Visits (Visit host p) (p.roster half) :=
      TypedArrayFamily.visits_iff.mpr fun e mem =>
        ⟨TypedCtorProto.ready e,performed_iff.mp (checked e (roster_subset mem))⟩
    generalize TypedCtorNew.options p.wide flags = fs
    induction fs with
    | nil => exact .done
    | cons _ _ ih => exact .next every ih
  · intro ok e mem
    have all := ok ⟨true,true,false⟩ (fun _ => rfl) true
    have first : Visits (Visit host p) (p.roster true) := by
      rw [TypedCtorNew.options] at all
      split at all <;> cases all with | next hit _ => exact hit
    exact performed_iff.mpr (TypedArrayFamily.visits_iff.mp first e mem).observed

def verify := check false

def PassWith (withDetach strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed withDetach p

def Pass := PassWith false

theorem both {withDetach : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withDetach p = true) (mode : Bool) :
    PassWith withDetach mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified.mp checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode
end JsProof.Test262.TypedCtorBuffer
