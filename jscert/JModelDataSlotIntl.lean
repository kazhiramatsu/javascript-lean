import JModelDataSlotProbe
import JModelPipeline
import Test262IntlSurface

/-!
Read the constructor identity or the back reference from the namespace
before applying the property helper. Retain the callable check for a
constructor attached to the Intl object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SlotTest.International
open Test262 Objects
open GeneratorMeta (key str)
open IntrinsicPlans (Checks equal ensure)
open IntrinsicType (Callability typeOf)
open Flow (Runs)
variable {S : Type} {sys : Flow.System (Heap S) PropertyComposition.Invocation Unit}
  {slot : DataProbe.Slot} {call : Calls S} {h t : Heap S}
  {i root id : ObjectId} {calls : Callability} {strict : Bool} {src : String}

open Test262.IntlSurface
variable {site : IntlSurface.Site} {p : IntlSurface.Program}

def assertions (site : IntlSurface.Site) (calls : Callability) (root id : ObjectId) :
    IntrinsicPlans.Code S Unit :=
  match site with
  | .member x =>
    IntrinsicPlans.seq (equal root (key x) (site.old id))
      (ensure (decide (typeOf calls (site.old id) = str "function")))
  | .back x => equal root (key x) (site.old id)
  | _ => .done ()

theorem checked : Checks h (assertions site calls root id) (Assertions site h calls root id) := by
  cases site with
  | member => exact Checks.both (Checks.get _ _ _) (Checks.test _)
  | back => exact Checks.get ..
  | _ => exact Checks.yes

def Ready (site : IntlSurface.Site) (h : Heap S) (calls : Callability) (i root id : ObjectId) :=
  Tested (IntrinsicPlans.seq (equal i site.attr (site.old id)) (assertions site calls root id))
    h i (site.slot id)

theorem ready : Ready site h calls i root id ↔ IntlSurface.Executed site h calls i root id := by
  rw [Ready,tested (Checks.both (Checks.get i site.attr (site.old id)) (checked (site := site) (calls := calls) (root := root) (id := id))),and_assoc]
  rfl

def Verified (p : IntlSurface.Program) :=
  IntlSurface.Matches p ∧ ∀ (S : Type) (h : Heap S) (calls : Callability) (i root id : ObjectId),
    IntrinsicOwn.HasSlot h i p.site.attr (p.site.slot id).descriptor →
    Assumptions p.site h calls i root id → Ready p.site h calls i root id

theorem verified : Verified p ↔ IntlSurface.Verified p :=
  and_congr Iff.rfl ⟨fun all S h c i root id slot live => ready.mp (all S h c i root id slot live),
    fun all S h c i root id slot live => ready.mpr (all S h c i root id slot live)⟩

theorem example_run (ok : Verified p) :
    ∃ h : Heap Unit, Ready p.site h (fun n => n == 1 && p.site.writable) 0 p.site.root 1 := by
  obtain ⟨h,performed⟩ := realized (verified.mp ok)
  exact ⟨h,ready.mpr performed⟩

theorem file {W Q R : Type} (machine : Flow.System W Q R) (s : W) :
    IntlSurface.Pass strict src ↔ Accepted machine s IntlSurface.lexAll IntlSurface.parse
      strict src Verified := by
  rw [accepted_iff,IntlSurface.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl verified.symm)

end JsProof.JSCert.Registered.SlotTest.International
