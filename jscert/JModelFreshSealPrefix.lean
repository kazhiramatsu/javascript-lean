import JModelProxyKeyVisit
import Test262FreshSealAllocation

/-! All three receiver kinds prevent extensions before asking for
keys. Both lookups on a proxy use the then-current state. Integer
index fallback is unavailable for a zero-length typed view. -/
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
open Objects.Integrity.Fresh (indexed zeroView live_zero)
open Objects.Integrity

def closed (h : Heap S) (target : ObjectId) (o : Object) := h.setNode target (close o)

structure Prefix (ops : Ops S) (h : Heap S) (i target : ObjectId) (o : Object) : Prop where
  slot : h.node target = some o
  prevent : ops.prevent h i = some (.normal true,closed h target o)
  keys : ops.keys (closed h target o) i = some (.normal o.ownKeys,closed h target o)

theorem ordinary_prefix (node : h.node i = some o) :
    Prefix ordinary h i i o := by
  refine ⟨node,?_,?_⟩
  · dsimp only [ordinary]
    rw [node]
    rfl
  · dsimp only [ordinary,closed]
    rw [Heap.node_setNode node]
    rfl

theorem typed_prefix {b : ObjectId} {e : Objects.TypedArrays.Element}
    (node : h.node i = some o) (empty : o.properties = []) :
    Prefix (indexed (zeroView i b e) true false) h i i o := by
  have same : (i == (zeroView i b e).id) = true := Nat.beq_refl i
  refine ⟨node,?_,?_⟩
  · dsimp only [indexed]
    rw [same]
    exact (ordinary_prefix node).prevent
  · have noKeys : o.ownKeys = [] := by
      rw [Object.ownKeys,Object.creationOrder,empty]
      rfl
    have length := (live_zero (i:=i) (b:=b) e).2
    dsimp only [indexed,closed]
    rw [same,length,noKeys,Heap.node_setNode node]
    change ((do
      guard ((close o).properties.isEmpty)
      pure (.normal [],h.setNode i (close o))) : Option (Objects.Outcome S (List Key))) = _
    rw [show (close o).properties = [] from empty]
    rfl

theorem before_walk {a : Product} (fit : Fits a ops h i target o) : Prefix ops h i target o := by
  cases fit with
  | plain node _ => exact ordinary_prefix node
  | indexed node empty _ _ => exact typed_prefix node empty
  | proxy node _ _ before after =>
    refine ⟨node,?_,?_⟩
    · dsimp only [Proxy.ops,Proxy.prevent]
      rw [Objects.Proxies.forwarded before.1 before.2.1 before.2.2]
      exact (ordinary_prefix node).prevent
    · dsimp only [Proxy.ops,Objects.Proxies.keys,closed]
      rw [Objects.Proxies.forwarded after.1 after.2.1 after.2.2,Heap.node_setNode node]
      rfl

end JsProof.JSCert.Registered.SealedFresh
