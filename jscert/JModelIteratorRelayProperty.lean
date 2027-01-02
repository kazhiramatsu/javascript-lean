import JModelIteratorRelayCount

/-!
For this method table a getter that returned an object would grow the heap. An object-valued lookup that leaves it unchanged therefore proves a matching data descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (ops)
open IteratorApply (Read read_iff)

theorem silent {op : Calls Cell}
    (grows : ∀ f id, op f (.object i) [] h = (.normal (.object id),h) → False) :
    Read op h i k (.object j) ↔ staticRead h i k = some (.object j) := by
  rw [IteratorApply.read_iff]
  refine ⟨?_,fun ok => IteratorPlan.static_get ok op⟩
  intro ok
  rw [Objects.get_iff,Objects.get] at ok
  unfold staticRead
  cases searched : search h i k h.nodes.length with
  | none => rw [searched] at ok; cases ok
  | some hit =>
    rw [searched] at ok
    cases hit with
    | none => cases ok
    | some pair =>
      obtain ⟨_,desc⟩ := pair
      cases desc with
      | data => cases ok; rfl
      | accessor get set _ _ =>
        cases get with
        | none => cases ok
        | some f => exact False.elim (grows f j (Option.some.inj ok))

theorem property :
    Read (ops s).call h i k (.object j) ↔ staticRead h i k = some (.object j) := by
  apply silent
  intro f id same
  have ran := (forwards (answer := (.normal (.object id),h)) s f (.object i) []).mpr same
  exact Nat.lt_irrefl _ (growth ran)

end JsProof.JSCert.Registered.IteratorForwarding
