import JModelIteratorRelayInvoke

/-!
Object-valued calls always grow this heap. The arrow creates one result and the identity route creates an arguments array plus a proxy.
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
open IteratorRelay (ops invoke)
open BoundForward (Binding)

theorem arrow_count {b : Binding}
    (ok : b.invoke (IteratorRelay.arrow s) h self args = some (.normal (.object i),t)) :
    t.nodes.length = h.nodes.length + 1 := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  · cases rest
    exact List.length_append
  · obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact List.length_append

theorem apply_count {b : Binding}
    (ok : IteratorRelay.applyIdentity s h b args = some (.normal (.object i),t)) :
    t.nodes.length = h.nodes.length + 2 := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  rw [IteratorTrace.array] at rest
  cases made : Arrays.literal (some IteratorTrace.arrayProto) (args.map some) with
  | none => rw [made] at rest; cases rest
  | some o =>
    rw [made] at rest
    dsimp only [IteratorTrace.allocate] at rest
    obtain ⟨vs,_,last⟩ := Assign.bind_some_iff.mp rest
    cases vs with
    | nil =>
      cases last
      change ((h.nodes ++ [o]) ++ [({} : Objects.Object)]).length = _
      rw [List.length_append,List.length_append]
      rfl
    | cons => cases last

def increment : Mode → Nat
  | .bind _ => 1
  | .relay => 2

theorem call_count (ok : (ops s).call fn self args h = (.normal (.object i),t)) :
    t.nodes.length = h.nodes.length + increment s.mode := by
  change (invoke s fn self args h).getD (IteratorTrace.stuck h) = _ at ok
  cases ran : invoke s fn self args h with
  | none => rw [ran] at ok; cases ok
  | some pair =>
    rw [ran] at ok
    change pair = _ at ok
    cases ok
    obtain ⟨b,_,call⟩ := Assign.bind_some_iff.mp ran
    cases step : s.mode <;> rw [step] at call
    · exact arrow_count call
    · exact apply_count call

theorem growth (ok : Ends (send s fn args) h (.normal (.object i)) t) :
    h.nodes.length < t.nodes.length := by
  have eq := (forwards (answer := (.normal (.object i),t)) s fn .undef args).mp ok
  rw [call_count eq]
  cases s.mode
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)

end JsProof.JSCert.Registered.IteratorForwarding
