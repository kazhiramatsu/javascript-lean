import Test262TypedSetRetryDispatch
import Test262TypedSetRetryInspect

/-!
Both outcomes permitted for the resize are covered. The statement
after set is reachable precisely if the resize could not allocate.
This keeps the harness sentinel distinct from an intrinsic TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Visits)
open KeyedTable.Read (Reader take word text)
open Assignments (ascii)
open IteratorResize.Read (nat)
open TypedArrayStates (Layout target targetId bufferId)
open TypedSetGate (secondary)
open TypedSetGate.Id (typedSrc)
open TypedSetCopy (slots load)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open DataViews (Bytes zeros)
open Resizable (Block)

def verify (p : Program) :=
  decide (p.family ≠ .all ∧ p.after < p.count ∧ p.count ≤ p.maximum ∧ p.maximum ≤ 4096)

def expected (ok : Bool) := if ok then Reason.typeError else .test262Error

structure Row (p : Program) (e : Element) : Prop where
  start : TypedSetCopy.Pair (p.src e) (p.dst e (p.block e)) p.count p.count
  aligned : (p.layout e).view.offset % e.bytes = 0 ∧
    (p.layout e).view.Fits (p.count*e.bytes)
  lookup : ∀ cap, TypedSetGate.Lookup (p.layout e) cap
  size : DataViews.toIndex (.ofNat (p.after*e.bytes)) = .ok (p.after*e.bytes)
  assertion : ∀ resources, ∃ t, Resizable.Resize bufferId (p.block e)
    (p.after*e.bytes) resources (resources,t) ∧
    Throws (p.src e) (p.dst e t) p.count (heap t) (expected resources)

theorem row {p : Program} (ok : verify p = true) (e : Element) : Row p e := by
  obtain ⟨_,short,fit,bound⟩ := of_decide_eq_true ok
  have length := Nat.le_trans fit bound
  have room : p.after*e.bytes ≤ (p.block e).maximum :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt short) fit)
  have present := unchanged length e
  refine ⟨present,⟨Nat.zero_mod _,?_⟩,TypedSetGate.lookup _,
    DataViews.index_natural (Nat.le_trans (Nat.mul_le_mul_right e.bytes
      (Nat.le_trans (Nat.le_of_lt short) length)) (by cases e <;> decide)),?_⟩
  · rw [TypedArrays.fixed_iff (count:=p.count) rfl]
    change 0+p.count*e.bytes ≤ _
    rw [Nat.zero_add]
    exact Nat.le_refl _
  · intro resources
    cases resources with
    | true => exact ⟨_,.transferred room,failed (smaller short e) _ _⟩
    | false => exact ⟨_,.unavailable room,returned present rfl _⟩

def Passed (p : Program) := Header ∧
  ∀ f : TypedArrayFamily.Features, f.direct = [.passthrough] ∧
    ∀ half, Visits (Row p) (p.family.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨header,fun f => ⟨f.only_passthrough,fun _ => TypedArrayFamily.visits_iff.mpr fun e _ => row ok e⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetRetry
