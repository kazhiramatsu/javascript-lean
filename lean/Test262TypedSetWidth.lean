import Test262TypedSetBigInt

/-!
Direct constructors use exactly the signed or unsigned view named
in the script. Their layout agrees with the passthrough projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetWidth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

open TypedSetBigInt (Visit)

abbrev Tokens := Lex.Tokens
abbrev Program := Element × TypedSetBigInt.Program
def lexAll := TypedSetBigInt.lexAll
def parse := TypedSetBigInt.Read.width
def verify (p : Program) := (Family.big.contains p.1) && p.2.accepts p.1

def Passed (p : Program) :=
  TypedArraySetup.Built (.direct p.2.count) p.1 .passthrough ∧
  (Request.direct p.2.count).layout p.1 .passthrough =
    TypedStaticStore.layout p.2.count p.1 .passthrough ∧ Visit p.2 p.1 .passthrough

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨b,good⟩ := Bool.and_eq_true_iff.mp ok
  have seen := (Family.big.admitted _ true).mpr ⟨b,.inl rfl⟩
  have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1).1).2
  let flags : Features := ⟨false,false,false⟩
  have direct : Factory.passthrough ∈ factories .mutable flags := .head _
  have size : (Request.direct p.2.count).ok p.1 = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans small (by decide)),rfl⟩
  exact ⟨TypedArraySetup.built (flags:=flags) size direct,rfl,TypedSetBigInt.visit seen direct good⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetWidth
