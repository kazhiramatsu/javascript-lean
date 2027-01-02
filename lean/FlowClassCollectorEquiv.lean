import FlowClassCollectorParsed

/-! All effective source programs satisfy the missing side conditions. Reuse the original tokens and program to translate between both certificates, with the same exit reason and heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

theorem complete_at_fuel (safe : Safe p.bound) (done : Trace false p n why t) :
    Trace true p (fuel p) why t ∧ ∃ pos, Layout (start p).1 t pos := by
  obtain ⟨i,h,ready,steps,observed⟩ := trace_iff.mp done
  obtain ⟨ran,layout⟩ := budget safe ready (ran_iff.mp ⟨n,steps⟩)
  exact ⟨trace_iff.mpr ⟨i,h,ready,ran,observed⟩,layout⟩

theorem parsed_trace {ts} (read : parse ts = some p) :
    (∃ n, Trace false p n why t) ↔ execute p = some (why,t) := by
  constructor
  · rintro ⟨n,ran⟩
    exact execute_iff.mp (complete_at_fuel (parsed_safe read) ran).1
  exact fun ok => ⟨fuel p,lifted (execute_iff.mpr ok)⟩

theorem parsed_iff {ts} (read : parse ts = some p) : Complete p ↔ Accepted p := by
  constructor
  · rintro ⟨n,why,t,run⟩
    exact ⟨why,t,(complete_at_fuel (parsed_safe read) run).1⟩
  rintro ⟨why,t,run⟩
  exact ⟨fuel p,why,t,lifted run⟩

theorem recovered {ts} (read : parse ts = some p) : Verified p ↔ check p = true :=
  complete_iff.symm.trans ((parsed_iff read).trans accepted_iff)

theorem checked_pass_iff {strict effective} :
    CheckedPass strict effective ↔ RegExpCollect.Pass strict effective := by
  refine ⟨fun hit => pass_iff.mp (includes hit),?_⟩
  rintro ⟨a,b,ts,p,lex,read,ok⟩
  exact ⟨a,b,ts,p,lex,read,(parsed_iff read).mp (complete_iff.mpr ok)⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
