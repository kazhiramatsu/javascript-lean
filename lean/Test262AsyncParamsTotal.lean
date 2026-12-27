import Test262AsyncParamsPlan
import Test262AsyncDelegateTotal

/- All native promise replies are settled. Failed constructor assertions
   still have complete executions, including the second $DONE call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams
open AsyncDelegate (Machine Runs Stored clean execute execute_iff)

structure Finished (n : Native) (l : Listener) (count : Bool) (t : Machine) : Prop where
  drained : clean t
  settled : Stored t.tasks 0 (receipts n l count)

set_option maxHeartbeats 800000 in
theorem total (n : Native) (l : Listener) (ok : Bool) :
    ∃ s t, launch n l = some s ∧ Runs s (plan n l ok) t ∧ Finished n l ok t := by
  rcases n with (⟨(_|_)⟩ | ⟨(_|_)⟩) <;> rcases l with (_ | ⟨(_|_)⟩) <;> cases ok
  all_goals first
    | exact ⟨_,_,rfl,.next (.reaction rfl rfl rfl)
        (.next (.reaction rfl rfl rfl) .idle),⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    | exact ⟨_,_,rfl,.next (.reaction rfl rfl rfl)
        (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle)),
        ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem unique {n : Native} {l : Listener} {count : Bool} {s t : Machine}
    (beginning : launch n l = some s) (ran : Runs s (plan n l count) t) :
    Finished n l count t := by
  obtain ⟨initial,last,opened,steps,final⟩ := total n l count
  cases Option.some.inj (opened.symm.trans beginning)
  have eq := Option.some.inj ((execute_iff.mpr steps).symm.trans (execute_iff.mpr ran))
  exact eq ▸ final

def checkQueue (n : Native) (l : Listener) (count : Bool) : Bool :=
  (launch n l).any fun s =>
    (execute s (plan n l count)).any fun t =>
      decide (clean t ∧ deliveries n l count = [Async.undef])

theorem queue_iff (n : Native) (l : Listener) (count : Bool) :
    checkQueue n l count = true ↔ l.describes n ∧ count = true := by
  obtain ⟨s,t,first,steps,done⟩ := total n l count
  rw [checkQueue,first,Option.any_some,execute_iff.mpr steps,Option.any_some,decide_eq_true_eq]
  rw [delivered_iff]
  exact ⟨And.right,fun h => ⟨done.drained,h⟩⟩

end JsProof.Test262.AsyncParams
