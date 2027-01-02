import FlowClassCountCalls

/-! Relate both semantics to the exact final heap for each allocation order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCount.CountFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Values (Datum)
open RegExpCursor (Context initial)
open RegExpCursor.CursorFlow (literalFields record_effect examine examine_effect observed_iff
  member member_iff member_effect)
open RegExpExecArguments.CallFlow (counted_iff)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff create create_effect)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpExec (lastKey)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
variable {h t : World} {k i : ObjectId} {x : Row} {p : Program} {c : Context} {name : String}
  {v : Datum} {out : Objects.Completion V} {clear : Bool} {xs ys : List Item}

theorem finished_iff {lit calls} :
    run name lit calls = some t ↔ Finished name lit calls t := by
  refine ⟨finished,?_⟩
  intro ok
  cases calls with
  | named a =>
    obtain ⟨k,u,made,_,rest⟩ := ok
    rw [run,made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases eq : RegExpCursor.create lit u
    rw [eq] at rest
    exact step_iff.mpr rest
  | inlineObject a =>
    rw [run]
    rw [Finished] at ok
    cases eq : RegExpCursor.create lit (reset initial name)
    rw [eq] at ok
    exact evaluated.mpr ok
  | resets xs =>
    rw [run]
    rw [Finished] at ok
    cases eq : RegExpCursor.create lit initial
    rw [eq] at ok
    exact evaluated.mpr ok

def Trace (p : Program) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p.count p.literal p.calls) initial) (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace p t ↔ Finished p.count p.literal p.calls t :=
  Flow.VM.execution_iff.trans call_iff

def Complete (p : Program) := ∃ t, Trace p t

theorem complete_iff : Complete p ↔ Verified p :=
  ⟨fun ⟨_,run⟩ => ⟨_,trace_iff.mp run⟩,fun ⟨_,ok⟩ => ⟨_,trace_iff.mpr ok⟩⟩

theorem checked_iff : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨_,run⟩
  rw [check,finished_iff.mpr (trace_iff.mp run)]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCount.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCount.CountFlow
