import FlowTypedPresenceRun
import ObjectPrototypeExotic

/-! An ordinary object may be linked to a non-ordinary prototype
without traversing that prototype's own chain. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ProxyPresence
open Objects (Heap ObjectId Key)
open Objects.Proxies (honorsOwn)
open Objects.Proxies.Presence (Hooks keyValue)
open ObjectEffect (Code chain next)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
open Objects.Prototypes (attach replace)
open Objects.Proxies (Link)

def connect (link : Heap S → ObjectId → Link) (i p : ObjectId) :
    Plan (Heap S) Q R Unit :=
  .read fun h =>
    match h.node i,h.node p with
    | some o,some _ =>
      if link h i = .ordinary ∧ link h p ≠ .ordinary ∧
          o.prototype ≠ some p ∧ o.extensible = true then
        .write (replace h i o (some p)) (.done ())
      else .blocked "unavailable exotic prototype"
    | _,_ => .blocked "missing prototype endpoint"

theorem connect_iff {link : Heap S → ObjectId → Link} {i p : ObjectId} {h t : Heap S} :
    Runs sys (connect link i p) h () t ↔ attach link h i p = some t := by
  rw [connect,Runs.read_iff,attach]
  cases h.node i with
  | none => exact ⟨fun r => (by cases r),fun r => (nomatch r)⟩
  | some o =>
    cases h.node p with
    | none => exact ⟨fun r => (by cases r),fun r => (nomatch r)⟩
    | some proto =>
      dsimp only [Bind.bind,Option.bind]
      split
      · change Runs _ _ _ _ _ ↔ some _ = some t
        rw [Runs.write_iff,Runs.done_iff,and_iff_right rfl,Option.some.injEq]
      · exact ⟨fun r => (by cases r),fun r => (nomatch r)⟩

end JsProof.Flow.ProxyPresence
