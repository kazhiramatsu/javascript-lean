import FlowClassStringCodesFile
import FlowClassStringLink
import Test262StringCodeUnits

/-! Feed the actual string returned by the static method to the charCodeAt chain. The intervening heap carries all effects of numeric coercion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeUnits.UnitsFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V)
open StringCodes.CodesFlow (call call_iff)
open Values (Text Datum)

def project (c : StringCodes.Call) (index : Nat) : Code Datum :=
  (call c).bind fun
  | .text s => StringCalls.CallFlow.link (link index) (.primitive (.text s))
  | _ => .blocked "expected a string result"

theorem project_iff {h c index d t} : Runs machine (project c index) h d t ↔
    Read h c index d t := by
  rw [project,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,run,rest⟩
    cases out with
    | text s =>
      have invoked := call_iff.mp run
      exact ⟨s,u,invoked,StringCodes.normal_valid invoked,StringCalls.CallFlow.link_iff.mp rest⟩
    | _ => cases rest
  rintro ⟨s,u,invoked,_,read⟩
  exact ⟨.text s,u,call_iff.mpr invoked,StringCalls.CallFlow.link_iff.mpr read⟩

def command (r : Row) : Code Unit :=
  (project r.factory r.index).bind fun d => expectTrue (Harness.strict d r.expected)

theorem program_iff {h xs t} : Runs machine (Flow.Series.compile command xs) h () t ↔
    Ran h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨_,_,actual,seen⟩ := Runs.bind_iff.mp one
      obtain ⟨hit,rfl⟩ := (Confirms.test ..).run.mp seen
      exact .more (project_iff.mp actual) (by rw [hit];rfl) (ih.mp tail)
    intro all
    cases all with
    | more got hit rest =>
      have yes {b : Bool} : (!b) = false → b = true := by cases b <;> intro ok <;> cases ok; rfl
      exact ⟨_,Runs.bind_iff.mpr
        ⟨_,_,project_iff.mpr got,(Confirms.test ..).run.mpr ⟨yes hit,rfl⟩⟩,
        ih.mpr rest⟩

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) StringCodes.initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodeUnits.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodeUnits.UnitsFlow
