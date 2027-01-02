import FlowIntrinsicVerifyFrozen
import FlowPropertiesState
import Test262DataProbe

/-!
Expose data-property trials to clients that perform other reads on
the same object. A failed deletion retains the entire heap. A successful
one removes exactly the specified slot after the restoration step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SlotTest
open Test262 Objects
open GeneratorMeta (key str)
open IntrinsicPlans (Checks equal ensure)
open IntrinsicType (Callability typeOf)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) PropertyComposition.Invocation Unit}
  {slot : DataProbe.Slot} {call : Calls S} {h t : Heap S}
  {i root id : ObjectId} {calls : Callability} {strict : Bool} {src : String}

def probe (call : Calls S) (i : ObjectId) (slot : DataProbe.Slot) : PropertyComposition.Code S :=
  if slot.configurable then
    PropertyComposition.probe call i slot.key slot.initial DataProbe.trial slot.writable
  else IntrinsicProbe.frozen call i slot.key slot.initial DataProbe.trial

theorem probed :
    Runs sys (probe call i slot) h () t ↔ DataProbe.Outcome slot call h i t := by
  rw [probe,DataProbe.Outcome]
  cases slot.configurable with
  | false => exact IntrinsicProbe.frozen_iff
  | true => exact PropertyComposition.probe_iff

theorem exact_heap (run : Runs sys (probe call i slot) h () t) :
    ∃ o, h.node i = some o ∧
      t = (if slot.configurable then h.setNode i (o.erase slot.key) else h) := by
  rw [probe] at run
  cases flag : slot.configurable <;> rw [flag] at run
  case false =>
    obtain ⟨⟨_,_,_,_,_,o,node,_⟩,stay⟩ := IntrinsicProbe.frozen_iff.mp run
    exact ⟨o,node,stay⟩
  case true =>
    obtain ⟨o,node,_,deleted⟩ := PropertyComposition.final_heap (PropertyComposition.probe_iff.mp run)
    exact ⟨o,node,deleted⟩

def chain (before : IntrinsicPlans.Code S Unit) (call : Calls S) (i : ObjectId)
    (slot : DataProbe.Slot) : PropertyComposition.Code S :=
  PropertyComposition.seq (IntrinsicProbe.bridge.lift _root_.id before) (probe call i slot)

variable {before : IntrinsicPlans.Code S Unit} {P : Prop}

theorem chained (ok : Checks h before P) :
    Runs sys (chain before call i slot) h () t ↔ P ∧ DataProbe.Outcome slot call h i t := by
  rw [chain,PropertyComposition.seq_iff]
  constructor
  · rintro ⟨_,front,trial⟩
    obtain ⟨proof,rfl⟩ := ok.mp (IntrinsicProbe.embed_iff.mp front)
    exact ⟨proof,probed.mp trial⟩
  · rintro ⟨proof,trial⟩
    exact ⟨h,IntrinsicProbe.embed_iff.mpr (ok.mpr ⟨proof,rfl⟩),probed.mpr trial⟩

def Tested (before : IntrinsicPlans.Code S Unit) (h : Heap S) (i : ObjectId)
    (slot : DataProbe.Slot) :=
  ∀ sys : Flow.System (Heap S) PropertyComposition.Invocation Unit,
    Runs sys (IntrinsicProbe.bridge.lift _root_.id before) h () h ∧
    ∀ call, ∃ t, Runs sys (chain before call i slot) h () t ∧ DataProbe.After slot h i t ∧
      ∀ u, Runs sys (chain before call i slot) h () u → u = t

theorem tested (ok : Checks h before P) :
    Tested before h i slot ↔
      P ∧ ∀ call, ∃ t, DataProbe.Outcome slot call h i t ∧ DataProbe.After slot h i t ∧
        ∀ u, DataProbe.Outcome slot call h i u → u = t := by
  constructor
  · intro all
    obtain ⟨read,each⟩ := all (Flow.plain (fun _ => .done ()))
    have holds := (ok.mp (IntrinsicProbe.embed_iff.mp read)).1
    refine ⟨holds,?_⟩
    intro call
    obtain ⟨u,run,after,one⟩ := each call
    exact ⟨u,((chained ok).mp run).2,after,fun v second =>
      one v ((chained ok).mpr ⟨holds,second⟩)⟩
  · rintro ⟨holds,each⟩ sys
    refine ⟨IntrinsicProbe.embed_iff.mpr (ok.mpr ⟨holds,rfl⟩),?_⟩
    intro call
    obtain ⟨u,run,after,one⟩ := each call
    exact ⟨u,(chained ok).mpr ⟨holds,run⟩,after,fun v second =>
      one v ((chained ok).mp second).2⟩

end JsProof.JSCert.Registered.SlotTest
