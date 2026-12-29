import Test262UsingSuspendFinish

/-!
Exact FIFO: releaseF1, releaseBody, releaseF2, cleanup, result and main settlement. The shared dispose operation expands each awaited call into a suspended and a resumed segment in a queue with no competing jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

def run (p : Program) : Option World := do
  let f ← UsingOrder.begin true p.preparation
  let (r,g) ← acquire p f
  let h ← launch r g
  let i ← worker r h
  let j ← caller r i
  let k ← departure p r j
  let l ← observe p k
  report l

def verify (p : Program) := (run p).isSome

def Passed (p : Program) : Prop :=
  ∃ f r g h i j k l out, UsingOrder.Created true p.preparation f ∧ Acquired p f r g ∧
    Preserved p r ∧ Launched r g h ∧ Worker r h i ∧ Caller r i j ∧
    Departed p r j k ∧ Observed p k l ∧ Reported l out

theorem verified {p} (yes : verify p = true) : Passed p := by
  cases r : run p with
  | none => rw [verify,r] at yes;cases yes
  | some out =>
    obtain ⟨f,started,rest⟩ := unpack r
    obtain ⟨⟨s,g⟩,got,rest⟩ := unpack rest
    obtain ⟨h,begin,rest⟩ := unpack rest
    obtain ⟨i,work,rest⟩ := unpack rest
    obtain ⟨j,call,rest⟩ := unpack rest
    obtain ⟨k,exit,rest⟩ := unpack rest
    obtain ⟨l,seen,last⟩ := unpack rest
    exact ⟨f,s,g,h,i,j,k,l,out,UsingOrder.created started,acquired got,preserved (acquired got),
      launched begin,woke work,called call,departed exit,observed seen,reported last⟩
end JsProof.Test262.UsingSuspend
