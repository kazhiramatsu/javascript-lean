import Test262TypedLocaleFailure

/-!
Validate the typed receiver for every constructor and argument factory.
The empty case has no hook or string conversion. The abrupt case
quantifies over both argument conventions and all separators for which
the one intermediate string fits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

def verify (p : Program) : Bool :=
  p.input.sample.check && decide (p.input.cells.length ≤ 10) &&
    match p.failure with
    | some f => check f p.input
    | none => p.input.cells.isEmpty

def Observed (a : Input) (s : Snapshot) : Option Fault → Prop
  | none => a.cells = [] ∧ ∀ S (steps : TypedArrays.Locale.Ops S) h sep args,
      Ran steps s.record h sep args (.normal [],h) 0
  | some f => Witnessed f a s

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  lookup : Lookup "toLocaleString" standard (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  run : ∀ le, ∃ mem, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    Observed p.input (p.input.sample.snapshot e f le mem) p.failure

def Passed (p : Program) := Roster p.input.family (Visit p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨eligible,cases⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sample,bound⟩ := Bool.and_eq_true_iff.mp eligible
  refine roster fun flags half e kind f maker => ⟨lookup _ _,fun le => ?_⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) sample kind maker le
  refine ⟨mem,ready,?_⟩
  have size : (p.input.sample.record e f).length = some p.input.cells.length := ready.length
  cases err : p.failure with
  | none =>
    rw [err] at cases
    have no : p.input.cells = [] := by
      cases list : p.input.cells with
      | nil => rfl
      | cons => change p.input.cells.isEmpty = true at cases;rw [list] at cases;cases cases
    rw [no] at size
    exact ⟨no,fun _ _ _ _ _ => TypedArrays.Locale.empty size⟩
  | some fault =>
    rw [err] at cases
    exact witnessed cases size (TypedJoin.indexed (of_decide_eq_true bound) ready)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedLocale
