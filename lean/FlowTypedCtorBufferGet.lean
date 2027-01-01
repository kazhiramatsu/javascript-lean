import FlowTypedCtorBufferArgument
import FlowLinearGuard

/-!
The value asserted by a callback is read through the two-node intrinsic
projection. The receiver is the freshly constructed typed array. The
descriptor holder is its shared prototype. An inherited getter is run
using the capacity produced by the last conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


open TypedArrayStates (Layout target)
open TypedArrayInstances (Getter)

def layout (w : Witness) : Layout :=
  ⟨w.view.element,w.view.offset,w.view.fixed⟩

theorem layout_eq {w : Witness} {l : Layout} {n : Nat} (seen : Reads e w l n) :
    layout w = l := by
  rw [← seen.same]
  rfl

def fallback : Calls Unit := fun _ _ _ h => (.typeError,h)

def getter (w : Witness) (g : Getter) (expected : Objects.Value) : Code State Unit :=
  .read fun s =>
    match s.cap with
    | .detached => .blocked "no live typed array"
    | .live n =>
      let l := layout w
      let h := TypedArrayFamily.projection l.kind .prototype g.key
      let k := TypedArrayProperties.propertyKey g.key
      let invoke := TypedArrayInstances.dispatch (l.store (.live n)) fallback
      fetch (get invoke h (address .prototype l.kind) k target 2) fun seen =>
        Flow.Linear.require (seen.1 = .normal expected) (.done ())

theorem getter_eq {w : Witness} {g : Getter} {expected : Objects.Value}
    (live : Observable e s w)
    (read : ∀ l n, Reads e w l n → TypedCtorNew.Access l n g expected) :
    effect (getter w g expected) s = some ((),s) := by
  obtain ⟨_,n,l,cap,seen⟩ := live
  have actual := get_iff.mp (read l n seen fallback)
  rw [getter,effect,cap]
  dsimp only
  rw [layout_eq seen,actual,fetch,require_eq]
  dsimp only
  rw [guard,ite_eq_left rfl]
  rfl

theorem length_eq {w : Witness} (live : Observable e s w) :
    effect (getter w .length (TypedArrayBrands.number (w.length.getD 0))) s = some ((),s) :=
  getter_eq live (fun _ _ seen => seen.length)

theorem offset_eq {w : Witness} (live : Observable e s w) :
    effect (getter w .byteOffset (TypedArrayBrands.number w.byteOffset)) s = some ((),s) :=
  getter_eq live (fun _ _ seen => seen.offset)

theorem buffer_eq {w : Witness} (live : Observable e s w) :
    effect (getter w .buffer (.object bufferId)) s = some ((),s) :=
  getter_eq live (fun _ _ seen => seen.buffer)

end JsProof.Test262.TypedCtorBufferComposition
