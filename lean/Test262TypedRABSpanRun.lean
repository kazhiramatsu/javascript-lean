import Test262TypedRABSpanObserve

/-!
CreateRabForTest writes twice each index using the real element
codec. If there are two resizes, the second acts on the result of the
first. Any clipped tail regrown by valueOf is zero initialized.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSpan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open IteratorResize (written Fill)
open TypedRABWindow (sub output target Choice Construct Equal)
open TypedArrays.Region (Constructed Fault)
open TypedSpecies (resultId)
open TypedRABCallback (choose)

def Prior (e : Element) (b t : Block) : Option Nat → Prop
  | none => t = b
  | some n => capacity n e ∧ Resizable.Resize 0 b (n*e.bytes) true (true,t)

theorem prior {p : Piece} {e : Element} {le : Bool} {b : Block}
    (image : Image e le (written 4) b) (small : p.prior.getD 4 ≤ 8) :
    ∃ t, Prior e b t p.prior ∧ Image e le p.entry t := by
  unfold Piece.entry
  cases kind : p.prior with
  | none => exact ⟨b,rfl,image⟩
  | some n =>
    rw [kind] at small
    obtain ⟨t,move,post⟩ := image.change (n:=n) small
    exact ⟨t,⟨indexed small e,move⟩,post⟩

structure Call (p : Piece) (e : Element) (le : Bool) (bytes : Bytes) (b t : Block) : Prop where
  writes : Fill e le 4 4 zeros bytes
  input : Image e le (written 4) (extent e 4 bytes)
  allocated : (p.view.view e).offset % e.bytes = 0 ∧ (p.view.view e).Fits (4*e.bytes)
  change : Prior e (extent e 4 bytes) b p.prior
  entry : Image e le p.entry b
  effect : Effect .subarray p.view p.entry p.args p.edit e le b t
  result : Observed p.view p.span e le t p.want

def Ran (p : Piece) (le : Bool) (e : Element) := ∃ bytes b t, Call p e le bytes b t

theorem called {p : Piece} (ok : p.check = true) (le : Bool) (e : Element) : Ran p le e := by
  obtain ⟨fit,early,late⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  obtain ⟨bytes,wrote⟩ := IteratorResize.fill e le (by decide : 4 ≤ 6) (Nat.le_refl 4) zeros
  have init := wrote.image (by decide)
  obtain ⟨b,earlier,entry⟩ := prior init early
  obtain ⟨t,effect⟩ := transition (r:=p.view) (a:=p.edit) (m:=.subarray)
    entry late (by intro falseEq;cases falseEq) p.args
  exact ⟨bytes,b,t,wrote,init,IteratorResize.construct fit e,earlier,entry,effect,
    observed effect.memory (accepts ok (format e).big)⟩
end JsProof.Test262.TypedRABSpan
