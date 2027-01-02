import JModelDataSlotProbe
import JModelPipeline
import Test262TemporalSurfaceRead

/-!
Verify Temporal namespace identity, constructor links, prototypes
and tags. Distinguish an ordinary non-null object from a callable
constructor before attempting the descriptor trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SlotTest.Temporal
open Test262 Objects
open GeneratorMeta (key str)
open IntrinsicPlans (Checks equal ensure)
open IntrinsicType (Callability typeOf)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) PropertyComposition.Invocation Unit}
  {slot : DataProbe.Slot} {call : Calls S} {h t : Heap S}
  {i root id : ObjectId} {calls : Callability} {strict : Bool} {src : String}

open Test262.TemporalSurface
variable {site : TemporalSurface.Site} {p : TemporalSurface.Program}

def slotOf (site : TemporalSurface.Site) (id : ObjectId) : DataProbe.Slot :=
  ⟨site.attr,site.original id,site.writable,site.configurable⟩

def assertions (site : TemporalSurface.Site) (calls : Callability) (root id : ObjectId) :
    IntrinsicPlans.Code S Unit :=
  match site with
  | .constructorLink x => equal root (key x) (site.original id)
  | .tag _ => .done ()
  | _ => IntrinsicPlans.seq
    (ensure (decide (typeOf calls (site.original id) = str "object")))
    (ensure (decide (site.original id ≠ .primitive .null)))

theorem checked : Checks h (assertions site calls root id) (Assertions site h calls root id) := by
  cases site with
  | constructorLink => exact Checks.get ..
  | tag => exact Checks.yes
  | _ => exact Checks.both (Checks.test _) (Checks.test _)

def Ready (site : TemporalSurface.Site) (h : Heap S) (calls : Callability) (i root id : ObjectId) :=
  Tested (IntrinsicPlans.seq (equal i site.attr (site.original id)) (assertions site calls root id))
    h i (slotOf site id)

theorem ready : Ready site h calls i root id ↔ TemporalSurface.Executed site h calls i root id := by
  rw [Ready,tested (Checks.both (Checks.get i site.attr (site.original id)) (checked (site := site) (calls := calls) (root := root) (id := id))),and_assoc]
  rfl

def Verified (p : TemporalSurface.Program) :=
  TemporalSurface.Matches p ∧ ∀ (S : Type) (h : Heap S) (calls : Callability) (i root id : ObjectId),
    IntrinsicOwn.HasSlot h i p.site.attr (p.site.descriptor id) →
    Assumptions p.site h calls root id → Ready p.site h calls i root id

theorem verified : Verified p ↔ TemporalSurface.Verified p :=
  and_congr Iff.rfl ⟨fun all S h c i root id slot live => ready.mp (all S h c i root id slot live),
    fun all S h c i root id slot live => ready.mpr (all S h c i root id slot live)⟩

theorem example_run (ok : Verified p) :
    ∃ h : Heap Unit, Ready p.site h (fun n => n == 1 && p.site.referencesConstructor) 0 2 1 := by
  obtain ⟨h,performed⟩ := realized (verified.mp ok)
  exact ⟨h,ready.mpr performed⟩

theorem file {W Q R : Type} (machine : Flow.System W Q R) (s : W) :
    TemporalSurface.Pass strict src ↔ Accepted machine s TemporalSurface.lexAll TemporalSurface.parse
      strict src Verified := by
  rw [accepted_iff,TemporalSurface.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl verified.symm)

end JsProof.JSCert.Registered.SlotTest.Temporal
