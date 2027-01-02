import FlowTypedSetDetachRun

/-! Preserve the receiver's layout and independent secondary backing
store, including the distinction between direct and helper-created
zero-length views. Check all factory visits and both byte orders. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetachComposition
open TypedSetDetach
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetDetach.Program} {k : Family}
  {f : Factory} {e : Element} {z : End State}
open TypedSetGate (sample layout secondary)
open TypedSetGate.Id (typedSrc)
open TypedSetGateComposition (Linked linked_iff Initialized initialized_iff)
open TypedArrayFactoryComposition (detachView release)
open TypedCtorNewComposition (expect expect_iff)
open TypedTransferPlans (Table table each ready)
open TypedArrayFamily (Visits)
open TypedArraySetup (factories)
open Objects.TypedArrays.Transfer (branded inspect)
variable {fs : List Factory} {half : Bool}

def Geometry (p : TypedSetDetach.Program) (e : Element) (f : Factory) :=
  (typedSrc ≠ targetId ∧ secondary ≠ bufferId) ∧
  Initialized p.main e (p.pick f) ∧
  (∀ ys, p.origin.typedCells = some ys → Initialized (sample p.family ys) e f) ∧
  (∀ cap, Linked (receiver p e f) cap) ∧
  Trace (detachView (receiver p e f)) (.live (p.initial.length*e.bytes)) () .detached ∧
  (∀ ys, p.origin.typedCells = some ys →
    Trace (detachView (layout ys e f)) (.live (ys.length*e.bytes)) () .detached) ∧
  (∀ i, (ops p).has i = branded (slots p e f) i) ∧
  ∀ h i, (ops p).info h i = inspect (slots p e f) (load p h e) i

theorem geometry_iff : Geometry p e f ↔ Realized p e f := by
  rw [Geometry,initialized_iff,release,and_iff_left rfl]
  constructor
  · rintro ⟨d,m,o,l,t,s,b,c⟩
    refine ⟨⟨d,m,fun ys hit => initialized_iff.mp (o ys hit),
      fun cap => linked_iff.mp (l cap),t,fun ys hit => (release.mp (s ys hit)).1⟩,b,c⟩
  · intro h
    exact ⟨h.distinct,h.main,fun ys hit => initialized_iff.mpr (h.other ys hit),
      fun cap => linked_iff.mpr (h.method cap),h.targetDetach,fun ys hit =>
        release.mpr ⟨h.sourceDetach ys hit,rfl⟩,h.brand,h.observed⟩

def Batch (p : TypedSetDetach.Program) (half : Bool) (fs : List Factory) :=
  Table (fun n _ _ => execute p n) (fun f e => Geometry p e f) fs (p.family.elements half)

theorem batch_iff : Batch p half fs ↔ All p half fs := by
  have loop : All p half fs ↔ ∀ f ∈ fs,
      Visits (fun e => Realized p e f ∧ Completed p) (p.family.elements half) := by
    apply each .done _ fs
    intro x xs
    exact ⟨fun h => by cases h with | next a b => exact ⟨a,b⟩,fun h => .next h.1 h.2⟩
  rw [Batch,loop]
  apply table
  intro f e
  exact (and_congr completed_iff geometry_iff).trans and_comm

def Checked (p : TypedSetDetach.Program) :=
  Trace (expect (p.family ≠ .all ∧ p.count = p.calls)) () () () ∧
  ready (execute p) ∧ ∀ (flags : Features) (half : Bool), Batch p half (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,expect_iff,completed_iff]
  exact ⟨fun ⟨⟨k,n⟩,ran,all⟩ => ⟨k,n,ran,fun f b => batch_iff.mp (all f b)⟩,
    fun h => ⟨⟨h.single,h.counter⟩,h.checked,fun f b => batch_iff.mpr (h.complete f b)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetDetach.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetDetach.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetDetachComposition
