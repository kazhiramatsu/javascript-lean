import JModelIteratorRelayWrapper
import JModelIteratorSchedule

/-!
Replay every wrapper request on the preceding heap. Splitting a call list preserves the exact heap at the cut.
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
open IteratorRelay (Steps drive)

abbrev Drive (s : IteratorRelay.State) (w : Handle) :=
  Series.Path (Perform s w)

theorem drive_iff : Drive s w h qs t ↔ Steps s w h qs t := by
  symm
  apply Series.by_steps
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil
  · intro a x rest b
    constructor
    · intro ok
      cases ok with
      | cons one more => exact ⟨_,perform_iff.mpr one,more⟩
    · rintro ⟨_,one,more⟩
      exact .cons (perform_iff.mp one) more

theorem drive_checked : Drive s w h qs t ↔ drive s w h qs = some t := by
  apply IteratorSchedule.fold (step := fun h q => IteratorRelay.perform s h w q)
  · exact fun {_ _ _} => perform_checked
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl

theorem append {left right : List Request} :
    Drive s w h (left ++ right) t ↔ ∃ u, Drive s w h left u ∧ Drive s w u right t :=
  Series.split

def Run (p : IteratorRelay.Program) (s : IteratorRelay.State) (w : Handle)
    (u : Memory) (xs : List V) :=
  ∃ h t, Ends (setup p.mode p.initial) IteratorFrom.initial s h ∧ Convert s h w t ∧
    Drive s w t p.calls u ∧ Ends (IteratorAuditLog.read s.graph.relay.log) u xs u

theorem unique {s' : IteratorRelay.State} {w' : Handle} {ys : List V}
    (first : Run p s w h xs) (second : Run p s' w' t ys) :
    s = s' ∧ w = w' ∧ h = t ∧ xs = ys := by
  obtain ⟨_,_,start,created,ran,read⟩ := first
  obtain ⟨_,_,a,b,c,d⟩ := second
  cases Option.some.inj ((setup_iff.mp start).symm.trans (setup_iff.mp a))
  cases Option.some.inj ((convert_checked.mp created).symm.trans (convert_checked.mp b))
  cases Option.some.inj ((drive_checked.mp ran).symm.trans (drive_checked.mp c))
  cases Option.some.inj ((IteratorAuditLog.read_iff.mp read).symm.trans
    (IteratorAuditLog.read_iff.mp d))
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.JSCert.Registered.IteratorForwarding
