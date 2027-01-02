import FlowTypedSetPayloadTransfer

/-! For arbitrary initial byte images, run the factory table over
the selected floating element types. The setup and the two fresh
views do not depend on the chosen initial NaN payloads. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPayloadComposition
open TypedSetPayload
open TypedSetCopy (EqualKind EqualBytes Payload srcBytes dstBytes source destination slots load)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawCopy rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features floats Visits)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
variable {h t : Bytes} {p : TypedSetPayload.Program} {n : Nat}
  {f : Factory} {e : Element} {z : End Bytes} {le : Bool}
open TypedSequencePlans (Grid grid_iff)
open TypedSetGateComposition (Linked linked_iff)
open TypedArraySetup (factories)
variable {half : Bool} {fs : List Factory}

def Side (n : Nat) (f : Factory) (e : Element) :=
  (∀ cap, Linked (TypedStaticStore.layout n e .passthrough) cap) ∧
  TypedSetCopy.Pair (source n e f) (destination n e) n n

theorem one_iff : (∀ h, Case n h f e ∧ Side n f e) ↔ Payload n e f := by
  constructor
  · intro all
    obtain ⟨one,set,live⟩ := all Objects.DataViews.zeros
    obtain ⟨src,dst,_⟩ := (case_iff live).mp one
    exact ⟨src,dst,fun cap => linked_iff.mp (set cap),live,
      fun h => ((case_iff live).mp (all h).1).2.2⟩
  · intro ok h
    exact ⟨(case_iff ok.live).mpr ⟨ok.sourceBuilt,ok.targetBuilt,ok.result h⟩,
      fun cap => linked_iff.mpr (ok.set cap),ok.live⟩

def Batch (n : Nat) (half : Bool) (fs : List Factory) :=
  ∀ h, Grid (step n h) (result n h) (Side n) fs (floats half)

theorem batch_iff : Batch n half fs ↔ All n half fs := by
  have grid (h) : Grid (step n h) (result n h) (Side n) fs (floats half) ↔
      ∀ f ∈ fs, Visits (fun e => Case n h f e ∧ Side n f e) (floats half) :=
    grid_iff (fun _ _ => Iff.rfl)
  have loop : All n half fs ↔ ∀ f ∈ fs, Visits (fun e => Payload n e f) (floats half) := by
    apply TypedTransferPlans.each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  rw [loop]
  constructor
  · intro h f m
    exact TypedArrayFamily.visits_iff.mpr fun e x => one_iff.mp fun mem =>
      TypedArrayFamily.visits_iff.mp ((grid mem).mp (h mem) f m) e x
  · intro all h
    exact (grid h).mpr fun f m => TypedArrayFamily.visits_iff.mpr fun e x =>
      one_iff.mpr (TypedArrayFamily.visits_iff.mp (all f m) e x) h

def Checked (p : TypedSetPayload.Program) :=
  Trace (expect (p.source.size = p.count)) () () () ∧
  ∀ (flags : Features) half, Batch p.count half (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,expect_iff]
  exact ⟨fun ⟨size,all⟩ => ⟨size,fun f b => batch_iff.mp (all f b)⟩,
    fun ok => ⟨ok.matching,fun f b => batch_iff.mpr (ok.complete f b)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetPayload.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetPayload.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetPayloadComposition
