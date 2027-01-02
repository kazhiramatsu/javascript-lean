import FlowClassCollectorTrace

/-! Recover the exact checked result at its budget, and the independent finite derivation over all budgets. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Flow.PostSchedule (schedule)
open Objects.Assign (indexKey lengthKey)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpMatch.AccessFlow (checked check_effect load load_effect)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpMatchOrder.OrderFlow (logEntry log_iff)
open RegExpCursor.CursorFlow (request request_iff request_effect)
open RegExpArray (Pair guardAt)
open RegExpExecArguments (read Saw)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff compareAt compare_effect compared_iff)
open Objects.PostTest (Action)
open StringScripts (World)
open StringScripts.StringFlow (Code V allocate)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text} {pair : Pair}

theorem execute_iff : Trace true p (fuel p) why t ↔ execute p = some (why,t) := by
  constructor
  · intro run
    obtain ⟨i,h,ready,steps,seen⟩ := trace_iff.mp run
    have first := Flow.Linear.runs_iff.mp (prepare_iff.mpr ready)
    rw [prepare_effect] at first
    rw [Flow.Linear.runs_iff,loop_effect] at steps
    have safe := safe_size ready
    have final := ((assert_effect _ _ safe).run.mp ((assert_iff safe).mpr ⟨seen,rfl⟩)).1
    rw [execute,first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [steps]
    dsimp only [Option.bind_some]
    rw [ite_eq_left final]
  intro hit
  obtain ⟨⟨i,h⟩,ready,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨_,_⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  dsimp only at done
  split at done
  next yes =>
    cases done
    refine trace_iff.mpr ⟨i,h,prepared ready,?_,observed yes⟩
    rw [Flow.Linear.runs_iff,loop_effect]
    exact ran
  next => cases done

def Complete (p : Program) := ∃ n why t, Trace false p n why t

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨n,why,t,run⟩
    obtain ⟨i,h,ready,steps,seen⟩ := trace_iff.mp run
    exact ⟨i,h,why,t,ready,ran_iff.mp ⟨n,steps⟩,fun _ _ _ hit => consistent steps hit,seen⟩
  rintro ⟨i,h,why,t,ready,ran,_,seen⟩
  obtain ⟨n,steps⟩ := ran_iff.mpr ran
  exact ⟨n,why,t,trace_iff.mpr ⟨i,h,ready,steps,seen⟩⟩

def Accepted (p : Program) := ∃ why t, Trace true p (fuel p) why t

theorem accepted_iff : Accepted p ↔ check p = true := by
  constructor
  · rintro ⟨why,t,hit⟩
    rw [check,execute_iff.mp hit]
    rfl
  intro ok
  cases eq : execute p with
  | none => rw [check,eq] at ok;cases ok
  | some out => exact ⟨out.1,out.2,execute_iff.mpr eq⟩

end JsProof.Test262.RegExpCollect.CollectionFlow
