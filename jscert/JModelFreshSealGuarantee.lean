import JModelFreshSealSteps

/-! The postcondition preserves every other location and the
entire payload. It quantifies over implementations of the five
methods, with an explicit implementation for the reverse direction. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SealedFresh
open Test262.FreshSeal
open Objects (Heap ObjectId Object Key)
open Objects.Integrity (Ops ordinary fixed close protect restrict)
open Objects.Integrity.Fresh (Seals post frame resulting)
open ProxyCommit (Stage stage)
open Flow.Integrity (Methods Models visit run operate)
open Flow.Linear (machine)
variable {S : Type} {i target : ObjectId} {o : Object} {p : Product}
  {ops : Ops S} {m : Methods S _root_.Empty _root_.Empty} {h t u : Heap S}

structure Guarantee (ops : Ops S) (h : Heap S) (i target : ObjectId) (o : Object) : Prop where
  flows : ∀ m, Models machine m ops → Steps m h i target o
  protectedSlot : (post h target o).node target = some (protect .sealed o)
  slots : (post h target o).extra = h.extra
  other : ∀ j, j ≠ target → (post h target o).node j = h.node j
  after : ∃ out, (post h target o).node target = some out ∧ out.extensible = false ∧
    out.prototype = o.prototype ∧ out.ownKeys = o.ownKeys ∧
    ∀ k, out.own k = (o.own k).map (restrict .sealed)

theorem guarantee (fit : Fits p ops h i target o) :
    Seals ops h i target o ↔ Guarantee ops h i target o := by
  constructor
  · intro result
    obtain ⟨node,slots,others⟩ := frame result
    exact ⟨fun _ ok => (steps ok fit).mp result,node,slots,others,resulting result⟩
  · intro g
    have ok := Flow.Integrity.models (Q:=_root_.Empty) (R:=_root_.Empty) machine ops
    exact (steps ok fit).mpr (g.flows _ ok)

structure Every (p : Product) : Prop where
  exampleHeap : ∃ (ops : Ops (Product × Unit)), ∃ h i target o,
    Layout p ops h i target o ∧ Guarantee ops h i target o
  all : ∀ {A : Type} {ops : Ops (Product × A)} {h : Heap (Product × A)}
      {i target o}, Layout p ops h i target o → Guarantee ops h i target o

theorem every : Successful p ↔ Every p := by
  constructor
  · rintro ⟨⟨ops,h,i,target,o,layout⟩,all⟩
    exact ⟨⟨_,_,_,_,_,layout,(guarantee layout.2).mp (all layout)⟩,
      fun ok => (guarantee ok.2).mp (all ok)⟩
  · intro result
    obtain ⟨ops,h,i,target,o,layout,_⟩ := result.exampleHeap
    exact ⟨⟨_,_,_,_,_,layout⟩,fun ok => (guarantee ok.2).mpr (result.all ok)⟩

end JsProof.JSCert.Registered.SealedFresh
