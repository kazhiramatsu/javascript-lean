import FlowErrorRenderRealm
import Test262ErrorIdentity

/-!
The internal Error brand is separate from every visible descriptor.
Sharing a constructor or prototype does not transfer the slot, nor does
overwriting an Error's visible properties remove its slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorBrandComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Heap ObjectId Key)
open ErrorRender (text noGetters ownsData)
open ErrorIdentity (V Store Target Subject Check Profile Ready seed ready)
open GlobalVisibility (ascii varKey)
open Values (Text)
variable {h t : Store} {v : V} {i : ObjectId}
  {obj : Objects.Object} {b : Bool} {r : Target} {k : ErrorIdentity.Kind}

def place (hasData : Bool) (o : Objects.Object) : Code Store ObjectId :=
  .read fun w =>
    let (j,u) := w.allocate o
    .write u <| if hasData then .write {u with extra := j :: u.extra} (.done j) else .done j

theorem place_eq (flag : Bool) (o : Objects.Object) (w : Store) :
    effect (place flag o) w = some (ErrorIdentity.place w flag o) := by
  cases flag <;> rfl

theorem place_iff : Trace (place b obj) h i t ↔ ErrorIdentity.place h b obj = (i,t) := by
  rw [Trace,trace_iff,place_eq,Option.some.injEq]

def brand : V → Code Store Bool
  | .object j => .read fun w => .done (ownsData w j)
  | _ => .done false

theorem brand_eq (value : V) (w : Store) :
    effect (brand value) w = some (ErrorIdentity.isError w value,w) := by
  cases value <;> rfl

theorem brand_iff : Trace (brand v) h b t ↔ ErrorIdentity.isError h v = b ∧ h = t := by
  rw [Trace,trace_iff,brand_eq,Option.some.injEq,Prod.mk.injEq]

theorem branded : Trace (brand v) h true t ↔ ErrorIdentity.Branded h v ∧ h = t :=
  brand_iff.trans (and_congr ErrorIdentity.isError_iff Iff.rfl)

theorem unchanged (j : ObjectId) (o : Objects.Object) :
    Trace (brand v) (h.setNode j o) b (h.setNode j o) ↔ Trace (brand v) h b h := by
  rw [brand_iff,brand_iff,ErrorIdentity.ignores_properties,and_iff_left rfl,and_iff_left rfl]

theorem selected (valid : Ready h) (path : Trace (place b obj) h i t) :
    h.node i = none ∧ t.node i = some obj ∧ Ready t ∧ Trace (brand (.object i)) t b t := by
  have eq := place_iff.mp path
  have old := h.allocate_fresh obj
  have key := ErrorIdentity.place_id h b obj
  have cell := ErrorIdentity.place_node h b obj
  have ok := valid.placed b obj
  have slot := valid.live.fresh b obj
  rw [eq] at key cell ok slot
  change i = h.nodes.length at key
  rw [key]
  exact ⟨old,cell,ok,brand_iff.mpr ⟨slot,rfl⟩⟩

end JsProof.Test262.ErrorBrandComposition
