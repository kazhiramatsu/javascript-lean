import FlowDynamicOptionFaultStart
import Test262DynamicOptionFault

/-!
A complete run includes FIFO callbacks and a result for every allocated
promise. Each source position forces its own callback observation and
a synchronous capability allocation without a host dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicOptionComposition.Fault
open DynamicOption
open Flow.Linear (Code effect fetch insist machine expansion isolate)
open Flow (Runs)

open DynamicOption.Fault (Failure World Issues Issued launch)
open AsyncGeneratorBrand (Job)

structure Accounted (p : Client) (s : World) (js : List Job) (t : World) : Prop where
  run : (implementation p).Trace s js t
  settled : ∀ i, i < t.tasks.fresh → ∃ answer, t.tasks.lookup i = some (.settled answer)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ p s js t, DynamicOption.Fault.Read.source strict source = some p ∧ Accounted p s js t

variable {p : Client} {s t : World} {js : List Job} {strict : Bool} {source : String}

theorem accounted_iff : Accounted p s js t ↔ DynamicOption.Fault.Accounted p s js t :=
  ⟨fun h => ⟨DynamicOption.Fault.completed ((implementation p).trace_iff.mp h.run),h.settled⟩,
   fun h => ⟨(implementation p).trace_iff.mpr h.run,h.settled⟩⟩

theorem pass_iff : Pass strict source ↔ DynamicOption.Fault.Pass strict source :=
  ⟨fun ⟨_,_,_,_,r,h⟩ => ⟨_,_,_,_,r,accounted_iff.mp h⟩,
   fun ⟨_,_,_,_,r,h⟩ => ⟨_,_,_,_,r,accounted_iff.mpr h⟩⟩

theorem check_iff (strict : Bool) (source : String) :
    DynamicOption.Fault.check source = true ↔ Pass strict source :=
  (DynamicOption.Fault.check_iff strict source).trans pass_iff.symm

theorem sound (ok : DynamicOption.Fault.check source = true) : ∀ strict, Pass strict source :=
  fun strict => (check_iff strict source).mp ok

theorem Accounted.observations (h : Accounted p s js t) :
    js = p.jobs ∧ t.data.data.values = p.entries ∧ t.data.data.reports = [Async.undef] ∧
      t.data.data.remaining = 0 ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  have ok := accounted_iff.mp h
  exact ⟨ok.order,ok.values,ok.reports,ok.remaining,ok.idle,ok.clean⟩

theorem Accounted.at_input (h : Accounted p s js t) {left right : List Call} {c : Call}
    (pos : p.calls = left ++ c :: right) :
    (∃ fault : Failure, Trace c (.reject fault.reason,fault.effects) ∧
      ∀ w : Interrupt.Store,
        Runs machine (continueWith c.specifier (.ok c.options)) w (.normal (.reject fault.reason))
          {w with fresh := w.fresh + 1}) ∧
    (AsyncGeneratorBrand.Site.inspect left.length .type,p.probe.expected left.length) ∈ js := by
  obtain ⟨⟨f,issued⟩,seen⟩ := (accounted_iff.mp h).toCompleted.at_input pos
  have run := trace_iff.mpr issued.1
  exact ⟨⟨f,run,fun _ => rejected run⟩,seen⟩

theorem Accounted.minimum (h : Accounted p s js t) (fuel : Nat) :
    p.driver.run fuel = some t ↔ p.jobs.length ≤ fuel :=
  (accounted_iff.mp h).minimum fuel

end JsProof.Test262.DynamicOptionComposition.Fault
