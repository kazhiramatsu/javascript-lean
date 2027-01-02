import JModelFreshSealGuarantee

/-! Instantiate the universal property with ordinary object updates,
a live view over a distinct buffer, and two forwarded proxy lookups.
These specialize the very same postcondition to real receivers. -/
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
open Objects.Integrity.Fresh (indexed zeroView forwards live_zero)
open Objects.Integrity.Proxy (Hooks)
open ProxyTransfer (callbacks implemented respond feeds)

variable {w : Heap (Product × S)}

theorem on_object {a : Test262.FreshSeal.State}
    (all : Every (.ordinary a)) (tag : w.extra.1 = .ordinary a)
    (slot : w.node i = some o) (distinct : o.Unique) :
    Steps ProxyKeySequence.direct w i i o :=
  (all.all ⟨tag,.plain slot distinct⟩).flows _ ProxyKeySequence.plain

theorem on_indexed {b : ObjectId} {buffer : Object} {e : Objects.TypedArrays.Element}
    (all : Every (.indexed e)) (tag : w.extra.1 = .indexed e)
    (slot : w.node i = some o) (no : o.properties = []) (diff : b ≠ i)
    (backing : w.node b = some buffer) :
    (zeroView i b e).length = some 0 ∧
      Steps (Flow.Integrity.methods (indexed (zeroView i b e) true false)) w i i o ∧
      (post w i o).node b = some buffer := by
  have ok := all.all ⟨tag,.indexed slot no diff backing⟩
  exact ⟨(live_zero _).2,ok.flows _ (Flow.Integrity.models _ _),
    (ok.other _ diff).trans backing⟩

def proxy (hooks : Hooks S) (call : Objects.Calls S) :=
  ProxyKeySequence.internal hooks (callbacks hooks.base call)
    (fun fn j t k f => respond (fun a => hooks.define a fn j t k f))

theorem on_proxy {handler : ObjectId} {hooks : Hooks (Product × S)}
    (all : Every .forward) (tag : w.extra.1 = .forward)
    (slot : w.node target = some o) (no : o.properties = []) (diff : target ≠ i)
    (before : forwards hooks w i target handler .preventExtensions)
    (after : forwards hooks (closed w target o) i target handler .keys)
    (call : Objects.Calls (Product × S)) :
    Steps (proxy hooks call) w i target o ∧
      (post w target o).node i = w.node i ∧
      (post w target o).node target = some (close o) := by
  have ok := all.all ⟨tag,.proxy slot no diff before after⟩
  have eq : protect .sealed o = close o := by rw [protect,close,no];rfl
  refine ⟨ok.flows _ ?_,ok.other _ (fun bad => diff bad.symm),?_⟩
  · exact ProxyKeySequence.models (implemented hooks.base call)
      (fun _ _ _ _ _ => feeds _)
  · exact ok.protectedSlot.trans (congrArg some eq)

end JsProof.JSCert.Registered.SealedFresh
