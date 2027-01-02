import JModelUint8GuardCases
import JModelUint8Delivery

/-!
Tie argument and constructor checks to the source-selected operation,
the intrinsic binding and its actual property lookup. The source view
is painted in the backing store before performing the test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8GuardFile
open Test262 Test262.Uint8Guard Objects
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Uint8Store (Target Viewed Points)
open BufferMoveComposition (fill fill_eq)
variable {p : Uint8Guard.Program} {b : Target}

def Allocated (b : Target) :=
  Buffers.Slots.create false b.bytes.length none = some (.array b.bytes.length none) ∧
  Buffers.inspect (.byteLength false) (some (.array b.bytes.length none)) =
    .normal (Buffers.sizeValue b.bytes.length) ∧
  (∀ id, (b.record id).outOfBounds = false ∧ (b.record id).length = some b.view.length) ∧
  ∀ id, ∃ h, Ends (fill id 0 b.bytes) DataViews.zeros () h ∧ ∀ le, Points id le h 0 b.bytes

theorem allocated_iff : Allocated b ↔ Viewed b := by
  constructor
  · rintro ⟨size,bytes,valid,memory⟩
    refine ⟨size,bytes,valid,fun id => ?_⟩
    obtain ⟨h,stores,read⟩ := memory id
    rw [AsyncMachine.relation,Flow.Linear.store_iff,fill_eq] at stores
    exact ⟨h,stores,read⟩
  · intro v
    refine ⟨v.allocate,v.observed,v.witness,fun id => ?_⟩
    obtain ⟨h,stores,read⟩ := v.source id
    exact ⟨h,by rw [AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]; exact stores,read⟩

def Evidence (p : Uint8Guard.Program) :=
  p.legal = true ∧ Uint8Store.Ready (.full p.seed) ∧
  (p.method.factory = false → Allocated (.full p.seed)) ∧
  Constructors.Binds MethodExtensions.edition26 p.method.path.names p.method.entry ∧
  (∀ call, Ends (.action (fun h => Objects.get call h (reference p.method)
    (key p.method.key) (.object (reference p.method)) 2) "codec lookup")
    (intrinsic p.method) (.normal (.object 2)) (intrinsic p.method)) ∧
  Uint8GuardCases.Evidence p

theorem evidence_iff : Evidence p ↔ Uint8Guard.Runs p := by
  constructor
  · rintro ⟨legal,safe,allocate,table,read,effects⟩
    exact ⟨legal,safe,fun h => allocated_iff.mp (allocate h),table,
      fun f => get_iff.mpr (ImmutableMachine.action.mp (read f)),
      Uint8GuardCases.evidence_iff.mp effects⟩
  · intro ok
    exact ⟨ok.legal,ok.safe,fun h => allocated_iff.mpr (ok.allocated h),ok.table,
      fun f => ImmutableMachine.action.mpr (get_iff.mp (ok.methodRead f)),
      Uint8GuardCases.evidence_iff.mpr ok.effect⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {profile : Uint8Guard.Profile} {strict : Bool} {src : String} :
    Uint8Guard.Pass profile strict src ↔ Accepted sys s Uint8Guard.lex Uint8Guard.parse
      strict src (fun p => p.profile = profile ∧ Evidence p) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,k,h⟩ => ⟨ts,p,l,r,k,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,k,h⟩ => ⟨ts,p,l,r,k,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.Uint8GuardFile
