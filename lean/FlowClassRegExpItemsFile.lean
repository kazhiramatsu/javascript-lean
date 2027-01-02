import FlowClassRegExpItemRun

/-! Execute observations on the exact heap returned by the matching
    procedure. The intrinsic-only checker agrees on this source domain. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpItems.ItemFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)

theorem original {p j t} : Returned p j t ↔ run p = some (j,t) := by
  refine ⟨?_,returned⟩
  intro done
  have clear := @native p
  unfold Returned at done
  unfold run
  generalize pair : start p = q at done clear ⊢
  obtain ⟨c,h⟩ := q
  obtain ⟨u,prep,access,hit,made⟩ := done
  have result := intrinsic (clear prep) (invoked.mpr hit)
  dsimp only at result ⊢
  rw [prepared_iff.mpr prep]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left (resolves.mpr access),result]
  dsimp only [Option.bind_some]
  have yes := present made
  cases lookup : t.node j with
  | none => rw [lookup] at yes; cases yes
  | some o => rfl

def program (p : Program) := (produce p).bind fun j => goals j p.goals

def Complete (p : Program) := ∃ t, Flow.VM.Trace Flow.Linear.expansion
  (Flow.VM.start (program p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,trace⟩
    obtain ⟨j,u,first,last⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp trace)
    have result := result_iff.mp first
    exact ⟨j,u,result,((goals_iff (item_origin result).2).mp last).1⟩
  rintro ⟨j,t,result,checks⟩
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind (result_iff.mpr result)
    ((goals_iff (item_origin result).2).mpr ⟨checks,rfl⟩))⟩

theorem complete_check {p} : Complete p ↔ check p = true := by
  rw [complete_iff]
  refine ⟨?_,verified⟩
  rintro ⟨j,h,result,all⟩
  have pass := (goals_iff (item_origin result).2).mpr ⟨all,rfl⟩
  rw [check,original.mp result]
  exact ((goals_effect ..).run.mp pass).1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpItems.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpItems.ItemFlow
