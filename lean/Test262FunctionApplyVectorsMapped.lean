import Test262FunctionApplyVectorsConverted
import Test262JSONForwardWrite

/-! A borrowed Array.prototype.map on a non-array arguments receiver uses ordinary ArrayCreate. The simple callback returns its first positional argument, irrespective of its own this or the index. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

def alloc (h : World) (_ : ObjectId) (len : Nat) : Option (Outcome State ObjectId) := do
  guard (len ≤ Arrays.maxLength)
  let (i,t) := h.allocate (Arrays.build (some 1) len [])
  return (.normal i,t)

def identity : World → ArrayCallback.Invocation → Option (Outcome State V)
  | h,⟨.object 14,.primitive .undef,[v,.primitive (.number _),.object _]⟩ =>
    some (.normal v,h)
  | _,_ => none

def mapOps : ArrayCallback.Ops State :=
  ⟨basic,(fun _ v => decide (v = (.object 14 : V))),identity,alloc,Iteration.ArrayFrom.arrayDefine⟩

def request (i : ObjectId) : ArrayCallback.Request :=
  ⟨.map,.object i,.object 14,none⟩

def frame (strict : Bool) (xs : List V) :=
  withMethods strict (Arguments.visible 0 xs) 10 2

def mapCall (strict : Bool) (h : World) (xs : List V) : Option (Outcome State V) := do
  let (i,t) := h.allocate (frame strict xs)
  ArrayCallback.invoke mapOps t (request i) xs.length

def Mapped (strict : Bool) (h : World) (xs : List V) (out : Outcome State V) :=
  ∃ i t tr, h.allocate (frame strict xs) = (i,t) ∧
    ArgumentScripts.aliases 0 [] xs = [] ∧
    ArrayCallback.Executes mapOps t (request i) tr ∧ tr.events.length ≤ xs.length ∧
    (tr.result,tr.heap) = out

theorem mapped {strict h xs out} (ok : mapCall strict h xs = some out) :
    Mapped strict h xs out := by
  unfold mapCall at ok
  cases step : h.allocate (frame strict xs) with
  | mk i t =>
    rw [step] at ok
    obtain ⟨tr,exec,room,sameOut⟩ := ArrayCallback.invoke_iff.mp ok
    exact ⟨i,t,tr,step,ArgumentLengthView.no_mapping _,exec,room,sameOut⟩

def append (h : World) (v : V) := JSONForwardWrite.push h h.extra.steps v

theorem appended {h v t} (ok : append h v = some t) :
    JSONForwardWrite.Pushed h h.extra.steps v t := JSONForwardWrite.pushed ok

def reset (h : World) : World :=
  let (i,t) := h.allocate (Arrays.build (some 1) 0 [])
  {t with extra := {t.extra with steps := i}}

end JsProof.Test262.FunctionApplyVectors
