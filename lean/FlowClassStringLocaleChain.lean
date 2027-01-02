import FlowClassStringLocaleDirect
import FlowSeries

/-! Restrict the engine agreement to calls in the complete list. Replaying a
    section with the enclosing script's domain produces the same trace endpoints. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleUnicode.LocaleFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (methods models)
open StringLocale (site initial)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (applyCase case_effect)
open Strings.LocaleCase (Domain)
variable {permit : Domain}

def Includes (permit : Domain) (xs : Program) :=
  ∀ a : Action, a ∈ xs → permit a.direction a.subject = true

def Trace (permit : Domain) (xs : Program) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (assertion permit) xs) initial)
    (Flow.VM.start (.done ()) initial)

theorem trace_iff {xs} (covers : Includes permit xs) : Trace permit xs ↔ Chain xs := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => .done⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    have allow := covers x (.head _)
    have rest := ih (fun a mem => covers a (.tail _ mem))
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨valid,eq⟩ := (assertion_iff allow).mp head
      rw [eq] at tail
      exact .cons valid (rest.mp tail)
    intro all
    cases all with
    | cons head tail => exact ⟨_,(assertion_iff allow).mpr ⟨head,rfl⟩,rest.mpr tail⟩

theorem includes (xs) : Includes (domain xs) xs := fun _ mem => supplies mem

def Script (xs : Program) := Trace (domain xs) xs

theorem script_iff {xs} : Script xs ↔ Chain xs := trace_iff (includes xs)

theorem append {p q} (x : Script p) (y : Script q) : Script (p ++ q) := by
  have left : Includes (domain (p ++ q)) p := fun _ mem => supplies (List.mem_append_left q mem)
  have right : Includes (domain (p ++ q)) q := fun _ mem => supplies (List.mem_append_right p mem)
  exact Flow.Series.trace_append.mpr ⟨_,(trace_iff left).mpr (script_iff.mp x),
    (trace_iff right).mpr (script_iff.mp y)⟩

theorem on_host {xs} (trace : Script xs) {a : Action} (member : a ∈ xs)
    {engine : Strings.LocaleCase.Host} (host : Strings.LocaleCase.Agrees engine (domain xs)) :
    Strings.LocaleCase.execute engine a.direction StringCalls.ops initial (receiver a) =
      some (.ok a.expected,initial) :=
  ((script_iff.mp trace).each member).runs member host StringCalls.ops initial

end JsProof.Test262.StringLocaleUnicode.LocaleFlow
