import Test262SmTypedPoisonRead

/-!
Use the actual source byte length. The Int32Array view must have omitted offset and count, be created on that buffer and agree on every field of the witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoison
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrayBrands (Entry)
open TryCatch (World)


open SmTypedBuffer (Slot Step Created One)
def backing (b : Nat) : Slot := ⟨"buffer",b⟩
def checkLength (b : Nat) : Step := ⟨"buffer",⟨.missing,.missing⟩,.size (b/4)⟩
def layout (b : Nat) : Layout := ⟨.int32,0,some (b/4)⟩
def expected (b : Nat) := (layout b).record (.live b)
def actual (b : Nat) :=
  (TypedArrays.Region.run ((checkLength b).call.input .int32 (backing b).back)
    targetId (backing b).live).1.toOption

def complete (b : Nat) := (backing b).small && SmTypedBuffer.check (backing b) (checkLength b)
  && decide (actual b = some (expected b))

structure Setup (b : Nat) : Prop where
  allocation : Created (backing b)
  view : One (backing b) (checkLength b) (.ok (expected b))
  transfer : TypedArraySetup.Detached (layout b) b

theorem Setup.record {b o} (ok : One (backing b) (checkLength b) o) :
    actual b = o.toOption := by
  unfold actual
  rw [TypedArrays.Region.run_iff.mpr ok.input]

theorem setup_iff {b} : complete b = true ↔ Setup b := by
  rw [complete,Bool.and_eq_true,Bool.and_eq_true,SmTypedBuffer.created_iff,
    SmTypedBuffer.check_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨alloc,o,done⟩,got⟩
    rw [Setup.record done] at got
    cases o with
    | error => cases got
    | ok w =>
      have eq : w = expected b := Option.some.inj got
      cases eq
      exact ⟨alloc,done,TypedArraySetup.detach _ _⟩
  · exact fun ok => ⟨⟨ok.allocation,_,ok.view⟩,Setup.record ok.view⟩

theorem Setup.size {b} (ok : Setup b) : (expected b).length = some (b/4) := by
  obtain ⟨_,eq,n,_⟩ := SmTypedBuffer.accepts_length ok.view (n:=b/4) rfl
  cases eq
  exact n

end JsProof.Test262.SmTypedPoison
