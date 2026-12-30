import Test262ShadowCatalogueCalls
import Test262AsyncPromise
import Test262ClassGenerator

/-!
The native promise has already fulfilled with no reactions. The generator
is allocated as suspendedStart. Both are non-callable objects, so the
boundary rejects each independently of iterator progress or job timing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCatalogue
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

def returned := ShadowEffects.asNum 1
def initialPromises : Async.State Unit := {}
def settled := initialPromises.alloc.notify 0 [] (.fulfilled (.scalar returned))

def settledPromise :=
  initialPromises.alloc.lookup 0 = some (.pending []) ∧
  initialPromises.alloc.settle 0 (.fulfilled (.scalar returned)) = some settled ∧
  settled.lookup 0 = some (.settled (.fulfilled (.scalar returned))) ∧
  settled.queue = [] ∧ settled.unhandled = []

theorem no_pending : settledPromise := ⟨rfl,rfl,rfl,rfl,rfl⟩

def activation : Classes.Activation :=
  ⟨ProxyForward.resultId,0,.undef,⟨[],{result:=.value (.literal returned)}⟩⟩

open Classes.Generators (allocate status)
def suspended :=
  ∀ h : Classes.Store, h.node (allocate h activation).1 = none ∧
    status (allocate h activation).2 (allocate h activation).1 = some (.suspendedStart activation) ∧
    (allocate h activation).2.extra.cell = h.extra.cell

theorem not_started : suspended := by
  intro h
  have z := Classes.Generators.suspended_start h activation
  exact ⟨z.1,z.2.1,z.2.2.1⟩

def origin : W := ⟨13,populated⟩
def entered (via : Bool) := advance via origin
def sent (via : Bool) := advance via (entered via)
def edited (via : Bool) : W := {advance via (sent via) with state:=after}
def rejected (via : Bool) := advance via (edited via)

def Calls (via : Bool) (arg out : Datum) :=
  Imported via origin .ordinary ∧
  Applies run 2 (entered via) (fetched via origin .ordinary) .undef []
    (.normal (.data (plain .ordinary)),entered via) ∧
  Imported via (entered via) .arrow ∧
  Applies run 2 (sent via) (fetched via (entered via) .arrow) .undef [.data arg]
    (.normal (.data out),sent via) ∧
  Imported via (sent via) .proxied ∧
  Applies run 2 (advance via (sent via)) (fetched via (sent via) .proxied) .undef []
    (.normal (.data (plain .proxied)),edited via) ∧
  Imported via (edited via) .promise ∧
  Applies run 2 (rejected via) (fetched via (edited via) .promise) .undef []
    (.thrown 0 .typeError,rejected via) ∧
  Imported via (rejected via) .generator ∧
  Applies run 2 (advance via (rejected via)) (fetched via (rejected via) .generator) .undef []
    (.thrown 0 .typeError,advance via (rejected via))

theorem calls (via : Bool)
    (ok : ShadowEffects.compute .times arg (ShadowEffects.asNum 2) = some out) :
    Calls via arg out :=
  ⟨imported _ _ _,direct _ _,imported _ _ _,doubled _ _ ok,imported _ _ _,
    applied (sent via).next via,imported _ _ _,(objects _ _).1,imported _ _ _,(objects _ _).2⟩

end JsProof.Test262.ShadowCatalogue
