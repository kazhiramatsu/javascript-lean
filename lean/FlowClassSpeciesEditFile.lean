import FlowClassSpeciesEditStep

/-! File equivalence for either realm policy. The host criterion
    directly fixes the number of guest realm creations admitted by the file. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesEdits.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SpeciesScripts.SpeciesFlow (Code ResultCode)

def Path (h : Realm) (ss : List Statement) (t : Realm) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command ss) h)
    (Flow.VM.start (.done ()) t)

theorem append {h xs ys t} :
    Path h (xs ++ ys) t ↔ ∃ mid, Path h xs mid ∧ Path mid ys t :=
  Flow.Series.trace_append

theorem compiled {ss : List Statement} (ok : ss.all Statement.supported = true) (h : Realm) :
    effect (Flow.Series.compile command ss) h = (execute h ss).map receipt := by
  induction ss generalizing h with
  | nil => rfl
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [Flow.Series.compile,execute]
    exact Flow.Linear.Framed.then_heap (command_effect s ok.1 h) (ih ok.2)

theorem path_iff {h ss t} (ok : ss.all Statement.supported = true) :
    Path h ss t ↔ Sequence h ss t := by
  rw [Path,Flow.Linear.trace_iff,compiled ok,← execute_iff]
  cases execute h ss with
  | none => constructor <;> intro no <;> cases no
  | some u =>
    constructor <;> intro p <;> cases p <;> rfl

theorem caught_at {h xs ys kind c t} :
    Path h (xs ++ .throws kind c :: ys) t ↔
      ∃ start out failed, Path h xs start ∧ Runs machine (call c) start out failed ∧
        SpeciesScripts.matchesError failed kind out = true ∧ Path failed ys t := by
  rw [append]
  constructor
  · rintro ⟨start,early,later⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff] at later
    obtain ⟨⟨⟩,failed,hit,last⟩ := later
    obtain ⟨out,seen,ok⟩ := caught.mp hit
    exact ⟨start,out,failed,early,seen,ok,Flow.VM.execution_iff.mpr last⟩
  · rintro ⟨start,out,failed,early,seen,ok,last⟩
    refine ⟨start,early,?_⟩
    rw [Path,Flow.VM.execution_iff,Flow.Series.compile,Runs.bind_iff]
    exact ⟨(),failed,caught.mpr ⟨out,seen,ok⟩,Flow.VM.execution_iff.mp last⟩

def Checked (cross : Bool) (ss : List Statement) : Prop :=
  admitted cross ss = true ∧ ∃ t, Path SpeciesScripts.initial ss t

theorem supported {cross ss} (ok : admitted cross ss = true) :
    ss.all Statement.supported = true := by
  rw [admitted,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem checked_iff {cross ss} : Checked cross ss ↔ Completes cross ss := by
  constructor
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,(path_iff (supported ok)).mp ran⟩
  · rintro ⟨ok,t,ran⟩
    exact ⟨ok,t,(path_iff (supported ok)).mpr ran⟩

def Pass (cross strict : Bool) (effective : String) : Prop :=
  ∃ a b ts ss, LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse cross ts = some ss ∧ Checked cross ss

theorem pass_iff {cross strict effective} :
    Pass cross strict effective ↔ SpeciesEdits.Pass cross strict effective := by
  constructor
  · rintro ⟨a,b,ts,ss,lexed,parsed,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,checked_iff.mp ran⟩
  · rintro ⟨a,b,ts,ss,lexed,parsed,ran⟩
    exact ⟨a,b,ts,ss,lexed,parsed,checked_iff.mpr ran⟩

end JsProof.Test262.SpeciesEdits.EditFlow
