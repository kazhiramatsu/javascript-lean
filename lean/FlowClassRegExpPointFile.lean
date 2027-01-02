import FlowClassRegExpAttemptGuard
import FlowSeries
import Test262RegExpPoint

/-! A fresh literal is allocated on the final heap of the previous test,
    including any match results and lastIndex updates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpPoint.PointFlow
open RegExpCursor (Context initial create allocated)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open RegExpAttempt.AttemptFlow (assertion assertion_iff)
open Flow (Runs)
open Flow.Linear (machine sequence)

def row (x : Case) : Code Unit :=
  RegExpCursor.CursorFlow.launch x.source fun c => RegExpAttempt.AttemptFlow.assertion true c x.subject x.expected

theorem row_iff {x h t} : Runs machine (row x) h () t ↔ Entered x h t := by
  rw [row,RegExpCursor.CursorFlow.launch,Flow.Linear.runs_iff,sequence,
    RegExpArray.ArrayFlow.create_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← Flow.Linear.runs_iff,assertion_iff]
  have f := allocated x.source h
  exact ⟨fun ok => ⟨f.1,f.2.1,f.2.2,ok⟩,fun ok => ok.observed⟩

def Trace (x : World) (xs : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Ran xs x t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .empty,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .next (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | next one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def Complete (xs : Program) : Prop := ∃ t, Trace initial xs t

theorem complete_iff {xs} : Complete xs ↔ Verified xs :=
  ⟨fun ⟨t,ran⟩ => ⟨t,trace_iff.mp ran⟩,fun ⟨t,ok⟩ => ⟨t,trace_iff.mpr ok⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpDelimiterScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpPoint.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpPoint.PointFlow
