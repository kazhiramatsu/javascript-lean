import Test262UsingLoopClassic
import Test262UsingLoopGenerator

/-!
An iterator cannot run its continuation until the iteration environment has completed its release. The final assertions read the actual cells of the callback or ordinary global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingLoop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

def iterate (p : Program) (f : Frame) : Option Frame := do
  let (i,t) ← produce f
  let (item,u) ← install p t i
  let v ← snapshot duringBody u
  let z ← release item duringBody v
  finish (create f).address z

def Iterated (p : Program) (f out : Frame) : Prop :=
  ∃ i item t u v z, Yielded f i t ∧ Installed p t i item u ∧ Recorded duringBody u v ∧
    Released item duringBody v z ∧ Completed (create f).address z out

theorem iterated {p f out} (ok : iterate p f = some out) : Iterated p f out := by
  obtain ⟨⟨i,t⟩,first,rest⟩ := unpack ok
  obtain ⟨⟨item,u⟩,got,rest⟩ := unpack rest
  obtain ⟨v,body,rest⟩ := unpack rest
  obtain ⟨z,dropped,last⟩ := unpack rest
  exact ⟨_,_,_,_,_,_,yielded first,installed got,recorded body,released dropped,completed last⟩

def step (p : Program) : Frame → Option Frame :=
  match p.checks with
  | .classic .. => classic p
  | .iterator .. => iterate p

def Stepped (p : Program) : Frame → Frame → Prop :=
  match p.checks with
  | .classic .. => Classic p
  | .iterator .. => Iterated p

theorem stepped {p f t} (ok : step p f = some t) : Stepped p f t := by
  rw [step] at ok
  rw [Stepped]
  cases checks : p.checks <;> rw [checks] at ok
  · exact counted ok
  · exact iterated ok

def run (p : Program) : Option Frame := do
  let f ← UsingOrder.begin p.async p.preparation
  let t ← step p f
  ResourceEffect.run p.observations t

def Executed (p : Program) (u : Frame) : Prop :=
  ∃ f t, UsingOrder.Created p.async p.preparation f ∧ Stepped p f t ∧
    ResourceEffect.Trace p.observations t u

theorem executed {p u} (ok : run p = some u) : Executed p u := by
  obtain ⟨f,init,rest⟩ := unpack ok
  obtain ⟨t,loop,last⟩ := unpack rest
  exact ⟨f,t,UsingOrder.created init,stepped loop,ResourceEffect.executed last⟩

def verify (helpers : Bool) (p : Program) : Bool :=
  decide (helpers = p.async) && (run p).any (fun u => UsingOrder.success p.async u.heap)

def Passed (helpers : Bool) (p : Program) : Prop :=
  helpers = p.async ∧ ∃ u, Executed p u ∧ UsingOrder.Succeeded p.async u.heap

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some h =>
    rw [r] at check
    exact ⟨same,h,executed r,UsingOrder.succeeded check⟩
end JsProof.Test262.UsingLoop
