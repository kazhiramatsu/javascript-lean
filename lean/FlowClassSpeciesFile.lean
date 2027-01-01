import FlowClassSpeciesCall

/-! Connect both realm policies to source and the same VM. After a
    caught failure, checks observe exactly the heap left by that throw. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def stmt : Statement → Code Unit := command call

theorem statement_effect (s h) : effect (stmt s) h = (step h s).map receipt := by
  apply command_effect
  cases s <;> first | exact True.intro | exact call_effect _

def Path (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile stmt ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} :
    Path h (xs ++ ys) t ↔ ∃ mid, Path h xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append


theorem path_iff {h ss t} : Path h ss t ↔ Sequence h ss t :=
  (Flow.Linear.Commands.series_trace (walk := execute) statement_effect
    (fun _ => rfl) (fun _ _ _ => rfl) ss).trans execute_iff

theorem raised {kind c h t} :
    Runs machine (stmt (.throws kind c)) h () t ↔
      ∃ out, Runs machine (call c) h out t ∧ matchesError t kind out = true := by
  rw [stmt,command,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,seen,last⟩
    rw [Runs.read_iff,Flow.Linear.runs_iff,Flow.Linear.test] at last
    cases ok : matchesError u kind out with
    | false => rw [ok] at last; cases last
    | true =>
      rw [ok] at last
      cases last
      exact ⟨out,seen,ok⟩
  · rintro ⟨out,seen,ok⟩
    refine ⟨out,t,seen,?_⟩
    rw [Runs.read_iff,ok]
    exact .done

theorem caught_at {h xs ys kind c t} :
    Path h (xs ++ .throws kind c :: ys) t ↔
      ∃ start out failed, Path h xs start ∧ Runs machine (call c) start out failed ∧
        matchesError failed kind out = true ∧ Path failed ys t := by
  rw [append]
  constructor
  · rintro ⟨start,early,later⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff] at later
    obtain ⟨⟨⟩,failed,hit,last⟩ := later
    obtain ⟨out,seen,ok⟩ := raised.mp hit
    exact ⟨start,out,failed,early,seen,ok,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨start,out,failed,early,seen,ok,last⟩
    refine ⟨start,early,?_⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff]
    exact ⟨(),failed,raised.mpr ⟨out,seen,ok⟩,Flow.VM.execution_iff.mp last⟩

def Checked (cross : Bool) (ss : List Statement) : Prop :=
  admitted cross ss = true ∧ ∃ t, Path SpeciesScripts.initial ss t


theorem checked_iff {cross ss} : Checked cross ss ↔ Completes cross ss := by
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mp ran⟩
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,path_iff.mpr ran⟩

def Pass (cross strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse cross ts = some ss ∧ Checked cross ss

theorem pass_iff {cross strict effective} :
    Pass cross strict effective ↔ SpeciesScripts.Pass cross strict effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lexed,parsed,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,ss,lexed,parsed,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,checked_iff.mpr ran⟩

end JsProof.Test262.SpeciesScripts.SpeciesFlow
