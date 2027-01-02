import JSourceCallReaderRun
import JSourceCallReaderContext
import JSourceCallReaderExact
import JSourceCallReaderReject

/-! Distinguish equal caller-visible outcomes with different private
heaps, a separating input and rejection of a malformed unused operand. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

def short := "(function(x){'use strict'; x=true; return x;})()"

theorem short_read : read short = some (.call Pipe.produce []) := by kernel_rfl

theorem same_return : compare many short = some .equivalent := by
  rw [compare,nested,short_read]
  rfl

theorem different_heaps (cfg : Input) :
    Same cfg many short ∧
    ∃ a b, Returns cfg F.state_initial_0 Binding.caller many a (Flow.flag true) ∧
      Returns cfg F.state_initial_0 Binding.caller short b (Flow.flag true) ∧
      Pipeline.Visible F.state_initial_0.val a.val b.val ∧
      Allocation a.val 16 ∧ Allocation b.val 6 ∧ a ≠ b := by
  obtain ⟨a,one,_,_,large,_⟩ := ordered cfg
  obtain ⟨b,two,_,small,_⟩ := initial cfg short_read
  have separate : a ≠ b := by
    intro eq
    have counter : index 16 = index 6 :=
      large.counter.symm.trans ((congrArg (fun s : St => s.val.atN 2) eq).trans small.counter)
    exact (by decide : 16 ≠ 6) (index_inj.mp counter)
  exact ⟨(same_iff cfg).mp same_return,a,b,one,two,
    (same_results same_return global one two).2,large,small,separate⟩

theorem differs : compare omitted pass = some (.different (Flow.flag true)) := by
  rw [compare,missing,sent]; rfl

theorem missing_vs_supplied (cfg : Input) :
    Separates cfg omitted pass (Flow.flag true) ∧
    ∃ cx a b, Nested.Entry F.state_initial_0 cx 1 (Flow.flag true) ∧
      Returns cfg F.state_initial_0 cx omitted a .undef ∧
      Returns cfg F.state_initial_0 cx pass b (Flow.flag true) := by
  have entry := Nested.enter Pipe.basis global.counter (x := Flow.flag true)
    (Pipeline.initial (.inr rfl)).value
  obtain ⟨a,_,one,_⟩ := actual cfg entry missing
  obtain ⟨b,two,_⟩ := receiver cfg entry
  exact ⟨counterexample cfg differs,_,a,b,entry,one,two⟩

theorem reject_unused :
    compare pass "(function(x){'use strict';return x;})(this,(function(x){return x;})())" = none :=
  compare_none.mpr (.inr bad_unused)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.short_read
#print axioms JsProof.JSCert.Source.CallReader.same_return
#print axioms JsProof.JSCert.Source.CallReader.different_heaps
#print axioms JsProof.JSCert.Source.CallReader.differs
#print axioms JsProof.JSCert.Source.CallReader.missing_vs_supplied
#print axioms JsProof.JSCert.Source.CallReader.reject_unused
