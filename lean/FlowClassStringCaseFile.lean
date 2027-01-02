import FlowClassStringCaseDirect
import FlowSeries

/-! Each complete source section admits one VM trace. Joining
    sections preserves the line feed used by the original reader. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCase.CaseFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (methods models)
open StringCaseLegacy (site initial)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (applyCase allPoints case_iff)

def Trace (xs : Program) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile assertion xs) initial)
    (Flow.VM.start (.done ()) initial)

theorem trace_iff {xs} : Trace xs ↔ Chain xs := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => .done⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨valid,eq⟩ := assertion_iff.mp head
      rw [eq] at tail
      exact .cons valid (ih.mp tail)
    intro all
    cases all with
    | cons head tail => exact ⟨_,assertion_iff.mpr ⟨head,rfl⟩,ih.mpr tail⟩

def Complete (body : String) :=
  ∃ p, Reads body p ∧ p ≠ [] ∧ Trace p

theorem join {left right} (a : Complete left) (b : Complete right) :
    Complete (left ++ "\n" ++ right) := by
  obtain ⟨p,first,nonempty,head⟩ := a
  obtain ⟨q,second,_,tail⟩ := b
  refine ⟨p ++ q,.join first second,?_,Flow.Series.trace_append.mpr ⟨_,head,tail⟩⟩
  cases p with
  | nil => exact False.elim (nonempty rfl)
  | cons => intro no; cases no

theorem section_iff {body} : Complete body ↔ Section body :=
  ⟨fun ⟨p,read,n,run⟩ => ⟨p,read,n,trace_iff.mp run⟩,
   fun ⟨p,read,n,rows⟩ => ⟨p,read,n,trace_iff.mpr rows⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Complete body

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCase.Pass strict effective :=
  ⟨fun ⟨a,b,s,h,c⟩ => ⟨a,b,s,h,section_iff.mp c⟩,
   fun ⟨a,b,s,h,c⟩ => ⟨a,b,s,h,section_iff.mpr c⟩⟩

end JsProof.Test262.StringCase.CaseFlow
