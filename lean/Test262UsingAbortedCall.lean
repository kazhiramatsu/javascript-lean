import Test262ResourceEffectCall
import Test262GeneratorMetaRealm

/-!
The getter name here refers to a hoisted function, never an accessor. Resolve the function first, then resolve Error in its body and execute the original throwing closure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAborted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open ResourceStack (load Reads load_iff)

def throwsError : ResourceEffect.Code := ⟨false,.fail none⟩

def fail (f : Frame) : Option (V × World) := do
  let id ← ResourceEffect.ref f.env f.heap "getResource"
  let env := {f.env with errorClass:=some 40}
  guard (load f.env.family f.heap 2 "Error" = some (.object 40))
  let result ← ResourceEffect.sync env ⟨id,.undef,[]⟩ f.heap
  let .error error := result.1 | none
  return (error,result.2)

def Failed (f : Frame) (e : V) (h : World) : Prop :=
  ∃ id, ResourceEffect.ref f.env f.heap "getResource" = some id ∧
    Reads f.env.family f.heap 2 "Error" (.object 40) ∧
    ResourceEffect.sync {f.env with errorClass:=some 40} ⟨id,.undef,[]⟩ f.heap = some (.error e,h)

theorem failed {f e h} (ok : fail f = some (e,h)) : Failed f e h := by
  obtain ⟨id,got,rest⟩ := unpack ok
  obtain ⟨_,ctor,rest⟩ := unpack rest
  obtain ⟨⟨r,t⟩,called,last⟩ := unpack rest
  cases r <;> cases last
  exact ⟨id,got,load_iff.mp (gate.mp ctor),called⟩

/-- Function code does not inspect its receiver, so plain calls agree
    across the sloppy implicit global and strict undefined receivers. -/
theorem insensitive (env : Env) (h : World) (id : ObjectId) (receiver : V) :
    ResourceEffect.execute env h ⟨id,receiver,[]⟩ throwsError.body =
      ResourceEffect.execute env h ⟨id,.undef,[]⟩ throwsError.body := rfl
end JsProof.Test262.UsingAborted
