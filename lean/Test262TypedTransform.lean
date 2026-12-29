import Test262TypedTransformRead
import Test262TypedTransformRun
import ObjectArrayDenseTrace

/-!
Bind every call to the same source and evaluate the enclosing dense-array traversal when present. Each fresh destination has an independent byte history.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

open ArrayCallback.Dense (ops request events executes buffer)

def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)
def table (rows : List V) : Heap Unit := ⟨[buffer none rows,{}],()⟩

def accepts (area : Area) (p : Program) (g : Check) (v : V) :=
  (capture g v).good area p.family p.xs

def Outer (area : Area) (p : Program) :=
  ∀ rows g, p.calls = .iterate rows g →
    ArrayCallback.Executes (ops noCall 1 (accepts area p g)) (table rows)
      (request 0 1) ⟨.normal .undef,table rows,events 0 1 0 rows⟩

structure Passed (area : Area) (p : Program) : Prop where
  nonempty : p.calls.trials.isEmpty = false
  outer : Outer area p
  all : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun k => Executed area p k f le)
      (p.family.elements half)) flags.factories

theorem accepted {area : Area} {p : Program} {rows : List V} {g : Check}
    (ok : (rows.map (capture g)).all (Trial.good area p.family p.xs) = true) :
    rows.all (accepts area p g) = true := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    exact Bool.and_eq_true_iff.mpr ⟨ok.1,ih ok.2⟩

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  have all := ok
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,live,small⟩,_⟩,_⟩,passed⟩ := ok
  refine ⟨live,?_,fun flags off half le => every fun f mem =>
    TypedArrayFamily.visits_iff.mpr fun k kind => executed all off mem kind le⟩
  intro rows g eq
  rw [eq,CallsFor.trials,List.length_map] at small
  rw [eq,CallsFor.trials] at passed
  have placed : (table rows).node 0 = some (buffer none rows) := rfl
  exact executes noCall 1 placed (Nat.le_trans small (by decide)) (accepted passed)

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedTransform
