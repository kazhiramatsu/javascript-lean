import FlowClassSlotDetach

/-! Observe a singleton map directly. A read-only data definition still
    delivers its last value to the parameter, whereas deletion and accessor
    replacement release the old value without importing a new one. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

variable {o : Object} {h : Store} {l : Link} {v : V}

theorem data {x w e c}
    (found : DescriptorScripts.lookup h l.name = some v)
    (own : o.own l.key = some (.data x w e c)) :
    Runs machine (refresh o [l]) h (if w then [l] else []) (bindName h l.name x) := by
  have run := refresh_iff.mpr (Refreshed.next (o := o) (l := l) found (.done _))
  rw [retain,updatedBinding,own] at run
  exact run

theorem removed (found : DescriptorScripts.lookup h l.name = some v)
    (own : o.own l.key = none) :
    Runs machine (refresh o [l]) h [] (bindName h l.name v) := by
  have run := refresh_iff.mpr (Refreshed.next (o := o) (l := l) found (.done _))
  rw [retain,updatedBinding,own] at run
  exact run

theorem replaced {g s e c} (found : DescriptorScripts.lookup h l.name = some v)
    (own : o.own l.key = some (.accessor g s e c)) :
    Runs machine (refresh o [l]) h [] (bindName h l.name v) := by
  have run := refresh_iff.mpr (Refreshed.next (o := o) (l := l) found (.done _))
  rw [retain,updatedBinding,own] at run
  exact run

theorem writes_live {i t} (written : Runs machine (through i l) h () t) :
    ∃ x obj e c, DescriptorScripts.lookup h l.name = some x ∧
      t.node i = some obj ∧ obj.own l.key = some (.data x true e c) :=
  (through_iff.mp written).index

end JsProof.Test262.ArgumentScripts.MapFlow
