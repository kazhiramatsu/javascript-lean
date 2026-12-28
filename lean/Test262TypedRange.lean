import Test262TypedRangeObserve

/-!
The helper enumerates factories outside constructors. Each row
allocates a fresh target. The two byte orders and either Float16Array
roster are covered. Only mutable factories are requested.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

inductive Sequence {α : Type} (P : α → Prop) : List α → Prop where
  | done : Sequence P []
  | next : P x → Sequence P xs → Sequence P (x::xs)

theorem sequence {α : Type} {P : α → Prop} {xs : List α}
    (seen : ∀ x ∈ xs, P x) : Sequence P xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    exact .next (seen x (.head _)) (ih fun _ hit => seen _ (.tail _ hit))

def Roster (k : Family) (visit : Element → Factory → Prop) :=
  ∀ flags : Features, ∀ half, Sequence
    (fun f => Visits (visit · f) (k.elements half)) (factories .mutable flags)

theorem roster {k : Family} {visit : Element → Factory → Prop}
    (every : ∀ (flags : Features) half, ∀ e ∈ k.elements half,
      ∀ f ∈ factories .mutable flags, visit e f) : Roster k visit := by
  intro flags half
  exact sequence fun f made => TypedArrayFamily.visits_iff.mpr fun e seen =>
    every flags half e seen f made

def verify (p : Program) := !p.rows.isEmpty && p.rows.all (fun r => r.check p.family)

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  rows : Roster p.family (fun e f => Sequence (fun r => Successful r p.family e f) p.rows)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨nonempty,condition⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,roster (fun _ _ _ seen _ visit => sequence fun r member =>
    successful ((checked_all _ _).mp condition r member) seen visit)⟩
  intro empty
  rw [empty] at nonempty
  cases nonempty

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRange
