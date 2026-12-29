import Test262TypedChangeKindRead

/-!
Each dead receiver is unreachable before the next allocation. We may
reuse local projection identities because no result or receiver escapes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedChange (Row Action Origin Invoked)
open TypedSpecies (initial State Memory Edit Changed symbol customId resultId call)
open SpeciesConstructor (ctorKey)
open TypedArrayFamily (address)
open TypedArrayInstances (created PrototypeRead)
open TypedArrays.Species (Created)
open TypedSameType (intrinsic allocate)
def verify (p : Program) := p.row.origin.source.via && p.row.valid

def order := [Override.other,.holder,.poison]

structure Call (r : Row) (e : Element) (f : Factory) (le : Bool) (o : Override) : Prop where
  edited : Edited o
  body : Invoked r e f le
  answered : SamePrototype e o.after r.origin.cells.length

structure Passed (p : Program) : Prop where
  switches : ∀ e, different e ≠ e ∧ intrinsic (different e) ≠ intrinsic e
  visits : ∀ flags : Features, flags.immutable = false → ∀ half le, Every (fun f =>
    Visits (fun e => Every (Call p.row e f le) order)
      (Family.numeric.elements half)) flags.factories

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨fun e => ⟨(distinct e).1,(distinct e).2.1⟩,fun flags off half le =>
    every fun f mem => TypedArrayFamily.visits_iff.mpr fun e seen => every fun o _ => ?_⟩
  exact ⟨edited o,TypedChange.invoke (flags:=flags) ok.2 seen (fun _ => off)
    (by rw [ok.1];exact mem) le,samePrototype _ _ _⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedChangeKind
