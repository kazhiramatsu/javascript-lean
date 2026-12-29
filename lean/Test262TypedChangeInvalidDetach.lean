import Test262TypedChangeInvalidBrand

/-!
An explicit region over each mutable buffer factory has the same
receiver and buffer identity across the host detach. Method lookup
remains valid and validation now rejects at bounds, not at the slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeInvalid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target firstId secondId)
open TypedArraySetup (Request)
open KeyedTable.Read (Reader take text datum)
open Assignments (ascii)
open TypedCallback.Read (family binding nat)
open TypedArrayBrands (Entry resolve enter)
open TypedArrayFamily (address projection)
open TypedArrayStates (bufferId)
open TypedArrays (read)

def Program.request (p : Program) : Request := .region p.count 0 p.size

def Fails (m : Method) (l : Layout) : Prop :=
  let h := projection l.kind .prototype (.named m.name)
  let k := TypedArrayProperties.propertyKey (.named m.name)
  let store := l.store .detached
  (∀ cb : Calls Unit, Get cb h (address .prototype l.kind) k target 2
    (.normal (.object m.entry.id),h)) ∧
  read store.slots target = some (TypedArrayStates.targetId,l.view) ∧
  TypedArrayBrands.call store (.object m.entry.id) target m.args = some (.fail .bounds)

theorem fails (m : Method) (l : Layout) : Fails m l := by
  have inherited := TypedArrayStates.inherited_method (installed m) l .detached m.args
  refine ⟨inherited.1,(l.receiver _).1,inherited.2.trans ?_⟩
  have invalid := TypedArrayStates.detached l
  cases m with
  | sort => exact TypedArrayStates.sort_first invalid (args:=[]) rfl
  | reverse | replace => exact TypedArrayStates.validate_first invalid

structure Checked (p : Program) (f : Factory) (k : Element) : Prop where
  instantiated : TypedArraySetup.Built p.request k f
  detachedBuffer : TypedArraySetup.Detached (p.request.layout k f) (p.request.capacity k)
  stopped : Fails p.op (p.request.layout k f)

def DetachLoop (p : Program) : Prop :=
  ∀ flags : Features, ∀ f ∈ TypedArraySetup.factories .buffers flags,
    ∀ half, Visits (Checked p f) (Family.numeric.elements half)

theorem detachLoop {p : Program}
    (ok : (Family.numeric.elements true).all p.request.ok = true) :
    DetachLoop p := by
  intro flags f selected half
  apply TypedArrayFamily.visits_iff.mpr
  intro k member
  have base := ((Family.numeric.admitted k half).mp member).1
  have full := (Family.numeric.admitted k true).mpr ⟨base,.inl rfl⟩
  have size := (Values.checked_all _ _).mp ok _ full
  exact ⟨TypedArraySetup.built size selected,TypedArraySetup.detach _ _,fails _ _⟩
end JsProof.Test262.TypedChangeInvalid
