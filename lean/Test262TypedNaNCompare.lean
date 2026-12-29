import Test262TypedNaNCompareRead
import Test262TypedNaNCompareLoop

/-!
A sample is allocated exactly once. Every helper input gets a new
control array and a fresh choice of admissible payloads. The same
strict inequality holds for both arrays, for every sampled position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open TypedArraySetup (factories)
open TypedArrayIndex (Snapshot)
open DataViews (History Encoding Admits replay Bytes Update)
open ByteConversions (Column atIndex)
open TypedColumn (Normalized Writes Built)
open TypedStaticStore (record layout)
open TypedNaNCopy (Float Inputs nan count column Cases visits nan_at)
open TypedArrayWrite (fromView fromHeap)
open DataViews.Overlay (applyTo)
open TypedArrays.Ranges (Runs runs_iff)
open TypedArrayStates (firstId secondId bufferId)

def verify (p : Program) := decide (p.size = p.method.width)

structure Row (p : Program) (e : Element) (f : Factory) (le : Bool) : Prop where
  precisionFound : ∃ s, precision (TypedArrayFamily.address .constructor e) = some s
  initialized : TypedArraySetup.Built (.via p.size) e f
  length : (sample p.method e f).length = some p.size
  bound : p.size = p.method.width
  counter : Counts p.method.width 0
  writes : Loop p.method e f le 0 DataViews.zeros

def Passed (p : Program) := Inputs ∧ Counts count 0 ∧
  ∀ (flags : Features) half le, Cases (fun e f => Row p e f le) half (factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine ⟨TypedNaNCopy.inputs,outer,fun flags half le => visits half fun f seen e is => ?_⟩
  have eq : p.size = p.method.width := of_decide_eq_true ok
  have small := Nat.le_trans (bounds p.method) (by decide : 3 ≤ 4096)
  refine ⟨selected is,?_,?_,eq,inner _,traversed is seen _ _ outer _⟩
  · rw [eq]
    exact TypedArraySetup.built (TypedStaticStore.sized e small) seen
  · rw [eq]
    exact TypedStaticStore.length small _ _

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedNaNCompare
