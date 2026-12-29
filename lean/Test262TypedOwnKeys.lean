import Test262TypedOwnKeysRun

/-!
Immutable host features, constructors, byte orders and prototype writes
are separate from the sequence of receiver-local observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayIndex (Prepared)
open TypedArrays.Keys (plan Ordinary)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding family finish nat)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open ByteConversions (Column)
open Assignments (ascii)

def verify (p : Program) :=
  !p.rows.isEmpty && p.rows.all (Row.check p.family p.style)

def Observed (p : Program) (e : Element) (f : Factory) (le : Bool) (r : Row) :=
  ∃ w, Made p.family e f le r.source w ∧ Returned w p.style r.expected

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  shared : TypedArrayOrdinary.Steps [] TypedArrayOrdinary.start
    (prefixWrites p.style) (initial p.style)
  run : Roster p.family fun e f => ∀ le, TypedRange.Sequence (Observed p e f le) p.rows

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,each⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,started _,roster (fun flags half e kind f factory le => ?_)⟩
  · intro no
    rw [no] at nonempty
    cases nonempty
  · refine TypedRange.sequence (fun r hit => ?_)
    obtain ⟨built,seen⟩ := Bool.and_eq_true_iff.mp ((checked_all _ _).mp each r hit)
    obtain ⟨small,count,expect⟩ := of_decide_eq_true seen
    obtain ⟨w,made,size⟩ := produced built kind factory le
    exact ⟨_,made,returned size small count expect⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedOwnKeys
