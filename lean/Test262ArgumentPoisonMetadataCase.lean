import Test262ArgumentCallee

/-! A strict zero-argument IIFE acquires the shared poison getter.
The helper's writes and deletion fail without modifying the fixed
slot. The integrity test is evaluated on the same unchanged object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentPoisonMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)
open ThrowerIntrinsic (realm Probed agrees observe)
open PrototypeGuards (Metadata Fields)

structure Program where
  member : Metadata
  fields : Fields
  frozen : Bool
  deriving Lean.ToExpr

def pin := ThrowerIntrinsic.callee true true .getter

theorem origin : pin = some thrower ∧
    ArgumentCallee.canonical = some (.object thrower) ∧
    realm.node thrower = some ThrowerIntrinsic.poison :=
  ⟨ThrowerIntrinsic.unmapped rfl _,ArgumentCallee.selected.1,ThrowerIntrinsic.present⟩

def check (p : Program) :=
  decide (pin = some thrower) && (agrees p.member p.fields &&
    decide (observe thrower .frozen = some (flag p.frozen)))

def Post (m : Metadata) :=
  Test262.Properties.WriteProbe PrototypeGlobals.invoke realm thrower m.key
    m.value m.trial false realm ∧
  Test262.Properties.delete realm thrower m.key = some (.normal false,realm) ∧
  Integrity.run Integrity.ordinary realm thrower (.check .frozen) = some (.normal true,realm)

theorem unchanged (m : Metadata) : Post m :=
  let trial := ThrowerIntrinsic.probed m
  ⟨trial.2.2.1,trial.2.2.2.1,ThrowerIntrinsic.frozen⟩

def Verified (p : Program) :=
  pin = some thrower ∧ Probed p.member ∧
  Value.primitive p.fields.value = p.member.value ∧
  p.fields.writable = false ∧ p.fields.enumerable = false ∧ p.fields.configurable = false ∧
  Post p.member ∧ p.frozen = true

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨x,w,e,f⟩ := ThrowerIntrinsic.agrees_iff.mp b
  refine ⟨of_decide_eq_true a,ThrowerIntrinsic.probed _,x,w,e,f,unchanged _,?_⟩
  have h : observe thrower .frozen = some (flag p.frozen) := of_decide_eq_true c
  rw [observe,ThrowerIntrinsic.frozen] at h
  change some (flag true) = some (flag p.frozen) at h
  exact (Datum.flag.inj (Value.primitive.inj (Option.some.inj h))).symm

end JsProof.Test262.ArgumentPoisonMetadata
