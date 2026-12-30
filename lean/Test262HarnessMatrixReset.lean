import Test262HarnessMatrixInput

/-!
reset creates an unreachable predecessor and a fresh target on each
invocation. A value assignment on the descriptor, when present, must
succeed before the definition. The helper's resulting heap, including
any deletion, is passed to the next reset.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessMatrix
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (Frame Attribute)
open HarnessRestore (install verifyWith Probed)
open DescriptorScripts (readKey)

def assign (b : Body) (d : ObjectId) (h : Store) : Option Store := do
  if !b.assignValue then return h
  let (.normal true,t) ← DescriptorScripts.writeMember h d (key "value")
    (HarnessProbe.asValue b.name) | none
  return t

def step (b : Body) (d : ObjectId) (h : Store) (p : Projection) : Option Store := do
  let t ← assign b d h
  let s ← install t d b.name
  let (request,a) ← project d s.h p
  let u ← verifyWith {s with h := a} request false
  return u.h

def Step (b : Body) (d : ObjectId) (h : Store) (p : Projection) (u : Store) : Prop :=
  ∃ t s request a v, assign b d h = some t ∧ install t d b.name = some s ∧
    t.node s.id = none ∧ s.name = b.name ∧ project d s.h p = some (request,a) ∧
    Probed {s with h := a} request false v ∧ v.h = u

theorem step_sound {b d h p u} (ok : step b d h p = some u) : Step b d h p u := by
  unfold step at ok
  obtain ⟨t,set,next⟩ := unpack ok
  obtain ⟨s,init,rest⟩ := unpack next
  obtain ⟨⟨request,a⟩,proj,last⟩ := unpack rest
  obtain ⟨v,pass,eq⟩ := unpack last
  obtain ⟨fresh,name,_⟩ := HarnessRestore.fresh_target init
  exact ⟨t,s,request,a,v,set,init,fresh,name,proj,HarnessRestore.probed pass,Option.some.inj eq⟩

theorem value_written {b : Body} {d h t} (enabled : b.assignValue = true)
    (ok : assign b d h = some t) :
    DescriptorScripts.writeMember h d (key "value") (HarnessProbe.asValue b.name) =
      some (.normal true,t) := by
  unfold assign at ok
  rw [enabled] at ok
  obtain ⟨⟨r,u⟩,write,rest⟩ := unpack ok
  cases r <;> try cases rest
  rename_i flag
  cases flag <;> cases rest
  exact write

end JsProof.Test262.HarnessMatrix
