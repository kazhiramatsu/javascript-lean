import Test262TypedRangeDetachRealm

/-!
The count projection is related to each typed buffer and view.
Initial stores are available for every helper and byte ordering.
A script is accepted only for an exact detaching TypeError and full
post-state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetach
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

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

def reached (p : Program) : Option (Outcome Nat Plan) → Bool
  | some (.typeError,t) => decide (t = result p.hook)
  | _ => false

def verify (p : Program) :=
  decide (p.count ≤ 65536) && accepted p.init &&
    reached p (prepare (machine p) start p.request)

def Selected (q : Request) (l : Layout) (c : Capacity) :=
  match q with
  | .copyWithin .. => Lookup "copyWithin" method l c
  | .fill .. => Lookup "fill" filler l c

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  source : Prepared p.count e f
  selected : Selected p.request (layout p.count e f) (.live (room p.count e))
  filled : ∀ le, ∃ h, TypedArrayIndex.Filled (active p.count e f) le 0
    (List.replicate p.count p.init.cell) DataViews.zeros h
  matchesSlots : Represents p e f

structure Passed (p : Program) : Prop where
  dense : ∀ n, p.init = .dense n → DenseInput p.count n
  all : Roster .numeric (Visit p)
  throws : Runs (machine p) start p.request (.typeError,result p.hook)
  invalid : (machine p).check (result p.hook) = none
  preserved : p.hook.change = true →
    Prototypes.Modified (detached start) typed (some array) (.normal true,result p.hook)
  abort : ∀ plan t, ¬ Runs (machine p) start p.request (.normal plan,t)

theorem reached_iff {p : Program} {answer : Option (Outcome Nat Plan)} :
    reached p answer = true ↔ answer = some (.typeError,result p.hook) := by
  constructor
  · intro ok
    cases answer with
    | none => cases ok
    | some pair =>
      obtain ⟨status,h⟩ := pair
      cases status with
      | typeError =>
        have eq := of_decide_eq_true ok
        rw [eq]
      | _ => cases ok
  · rintro rfl
    exact decide_eq_true rfl

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨input,answer⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,cell⟩ := Bool.and_eq_true_iff.mp input
  have bound := of_decide_eq_true small
  have step := TypedArrays.Ranges.runs_iff.mp (reached_iff.mp answer)
  refine ⟨fun n _ => dense bound n,roster ?_,step,after_hook p,?_,no_plan step⟩
  · intro flags half e seen f hit
    have valid := ready (e:=e) bound hit
    refine ⟨valid,?_,initialized cell seen p.count f,represented valid⟩
    cases p.request with
    | fill => exact fill_lookup _ _
    | copyWithin => exact copy_lookup _ _
  · intro changed
    rw [result,ite_eq_left changed]
    exact reparented

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRangeDetach
