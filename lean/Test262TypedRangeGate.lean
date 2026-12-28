import Test262TypedRangeGateEffect

/-!
Both overload families convert arguments even on a zero-length
receiver. No normal plan and no second conversion are admitted on
the expected exceptional path.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGate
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
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

def execute (p : Program) (size : Option Nat) :=
  operations (fun _ => size) coercion (isBig p.family)

def verify (p : Program) :=
  Supply.factory.support .mutable p.cells &&
  (p.family.elements true).all (fun e => p.cells.all (exactCell e)) &&
  accepts p.expectTest (prepare (execute p (some p.cells.length)) start p.request)

def Program.method (q : Request) (l : Layout) (capacity : TypedArrays.Capacity) :=
  match q with
  | .copyWithin .. => Lookup "copyWithin" TypedRange.method l capacity
  | .fill .. => Lookup "fill" filler l capacity

def Visit (p : Program) (e : Element) (f : Factory) :=
  let w := view .factory p.cells e f
  let ops := execute p w.length
  Program.method p.request (layout p.cells e f) w.capacity ∧
  (∀ le, ∃ h, Initialized .factory p.cells e f le h) ∧
  Runs ops start p.request (expected p.expectTest) ∧
  (∀ plan t, ¬ Runs ops start p.request (.normal plan,t))

def Passed (p : Program) := Roster p.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨check,error⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨support,all⟩ := Bool.and_eq_true_iff.mp check
  refine roster (fun flags half e seen f visit => ?_)
  have belongs : e ∈ p.family.elements true :=
    (p.family.admitted _ _).mpr ⟨((p.family.admitted _ _).mp seen).1,.inl rfl⟩
  have build := TypedSetTables.initialized (flags:=flags) (policy:=.mutable)
    support ((checked_all _ _).mp all _ belongs) visit
  obtain ⟨_,init⟩ := build false
  refine ⟨?_,build,?_⟩
  · cases p.request with
    | copyWithin => exact copy_lookup _ _
    | fill => exact fill_lookup _ _
  · rw [init.size]
    have done := TypedArrays.Ranges.runs_iff.mp (exact_error error)
    exact ⟨done,no_plan done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedRangeGate
