import FlowClassStringSearchRun

/-! The bounded checker is sufficient for the exact semantic trace.
    Both formulations keep the complete boundary heap at every cut. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringSearch.SearchFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World Argument Statement initial)
open StringScripts.StringFlow (Code plain plain_models)

def Trace (d : Domain) (h : World) (xs : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (command d) xs) h)
    (Flow.VM.start (.done ()) u)

theorem append {d h xs ys u} :
    Trace d h (xs ++ ys) u ↔ ∃ t, Trace d h xs t ∧ Trace d t ys u :=
  Flow.Series.trace_append

theorem bounded_iff {h xs u} :
    Trace .bounded h xs u ↔ run h xs = some u :=
  Flow.Linear.Commands.series_trace (walk := run) (run := execute .bounded)
    (command_effect .bounded) (fun _ => rfl) cons_eq xs

theorem precise_trace_iff {h xs u} : Trace .precise h xs u ↔ Runs h xs u := by
  rw [Trace,Flow.VM.execution_iff]
  constructor
  · induction xs generalizing h with
    | nil =>
      intro hit
      cases Flow.Series.empty.mp hit
      exact .nil
    | cons x xs ih =>
      intro hit
      obtain ⟨_,head,tail⟩ := Flow.Series.cons.mp hit
      obtain ⟨s,expanded,entry,seen⟩ := command_iff.mp head
      exact .cons expanded entry seen (ih tail)
  · intro proof
    induction proof with
    | nil => exact Flow.Series.empty.mpr rfl
    | cons expanded entry seen _ ih =>
      exact Flow.Series.cons.mpr ⟨_,command_iff.mpr ⟨_,expanded,entry,seen⟩,ih⟩

theorem transfer {h xs u} (ran : Trace .bounded h xs u) : Trace .precise h xs u :=
  precise_trace_iff.mpr (runs (bounded_iff.mp ran))

def Complete (d : Domain) (xs : Program) := calls xs = true ∧ ∃ u, Trace d initial xs u

theorem check_iff {xs} : Complete .bounded xs ↔ check xs = true := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨call,_,trace⟩
    rw [bounded_iff.mp trace]
    exact ⟨call,rfl⟩
  · rintro ⟨call,hit⟩
    cases record : run initial xs with
    | none => rw [record] at hit;cases hit
    | some u => exact ⟨call,u,bounded_iff.mpr record⟩

theorem complete_iff {xs} : Complete .precise xs ↔ Verified xs :=
  ⟨fun ⟨call,_,ran⟩ => ⟨specified,call,_,precise_trace_iff.mp ran⟩,
    fun ⟨_,call,_,ran⟩ => ⟨call,_,precise_trace_iff.mpr ran⟩⟩

theorem checked {xs} (ok : check xs = true) : Complete .precise xs :=
  let ⟨call,_,ran⟩ := check_iff.mpr ok
  ⟨call,_,transfer ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete .precise p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringSearch.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringSearch.SearchFlow
