import Test262IntlSupportedDefaultReceiver
import Test262IntlSupportedListsHelper

/-!
Offer the constructor and method lookup proofs outside the pinned helper
roster too. In particular Segmenter and DurationFormat are direct calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlAvailable
open Values Objects


open Intl (Service)
open Intl.ResolvedRequest (Resolution)
open IntlConstruction (ctor proto proper selected)
open IntlSupportedDefault (Receiver creates parent method record resolve made)
open ConstructorRealm (instanceObject)

def Site (s : Service) : Prop :=
  IntlReject.Exposed s ∧
  (IntlReject.methodHeap s).node ctor = some (IntlReject.holder s) ∧
  (IntlReject.holder s).own (GeneratorMeta.key "supportedLocalesOf") =
    some IntlReject.slot ∧
  ∀ d, Receiver s d

theorem site {s : Service} (ok : creates s = true) : Site s := by
  rw [creates,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨IntlSupportedLists.exposed s ok.1.1,rfl,Object.own_put ..,?_⟩
  intro d
  refine ⟨proper (selected ok.1.2) ok.2,?_,?_,rfl,?_,?_⟩
  · have ne := ok.1.1
    cases s <;> first | exact .tail _ (.head _) | exact False.elim (ne rfl)
  · exact ⟨some ⟨proto,.data (.object method) true false true⟩,
      .parent (o:=instanceObject proto) (Heap.node_allocate _ _) rfl rfl
        (.own (o:=parent s) rfl (Object.own_put ..)),.data⟩
  · rw [resolve,Intl.enter,Intl.register,ite_eq_left rfl,decide_eq_true rfl]
    rfl
  · intro call
    exact ⟨_,.own (Heap.node_allocate (made s) (record d)) (Object.own_put ..),.data⟩

theorem every_site : ∀ s ∈ IntlConstruction.roster, Site s := by
  intro s mem
  exact ⟨IntlSupportedLists.helper.exposed s mem,rfl,Object.own_put ..,
    IntlSupportedDefault.receiver s mem⟩

end JsProof.Test262.IntlAvailable
