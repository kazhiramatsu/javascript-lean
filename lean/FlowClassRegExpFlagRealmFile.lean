import FlowClassRegExpFlagTrial
import FlowSeries

/-! The second capture starts after allocation of the first snapshot.
    Successful trials retain the intrinsic tables and every allocated error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagRealm.PairFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open RegexpFlagProperty.FlagFlow (Code equal equal_iff)
open PrimitiveHome (key)
open Flow.Linear (fetch Confirms expectTrue)

def Trace (p : Pair) (h : Heap Unit) (xs : List Trial) (t : Heap Unit) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (attempt p) xs) h) (Flow.VM.start (.done ()) t)

theorem append {p h xs ys t} :
    Trace p h (xs ++ ys) t ↔ ∃ u, Trace p h xs u ∧ Trace p u ys t :=
  Flow.Series.trace_append

theorem trace_iff {p h xs t} (std : Standard p h) : Trace p h xs t ↔ Runs p h xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing h t with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Runs.done,fun yes => by cases yes; rfl⟩
  | cons a xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,step,tail⟩
      have yes := (attempt_iff std).mp step
      exact .next yes ((ih (retained yes)).mp tail)
    intro yes
    cases yes with
    | next step rest => exact ⟨_,(attempt_iff std).mpr step,(ih (retained step)).mpr rest⟩

def scriptPlan (program : Program) : Code Unit :=
  (prime program.flags).bind fun _ => Flow.Series.compile (attempt program.flags) program.tests

def Complete (p : Program) := p.tests.isEmpty = false ∧
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (scriptPlan p) (initial p.flags)) (Flow.VM.start (.done ()) t)

theorem tables {p h} (ready : Ready p h) : Standard p h := by
  obtain ⟨_,_,_,last⟩ := ready
  exact last.retained

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨ok,t,ran⟩
    obtain ⟨_,h,first,rest⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    have r := prime_iff.mp first
    exact ⟨ok,h,t,r,(trace_iff (tables r)).mp (Flow.VM.execution_iff.mpr rest)⟩
  rintro ⟨ok,h,t,r,yes⟩
  have history := (trace_iff (tables r)).mpr yes
  exact ⟨ok,t,Flow.VM.execution_iff.mpr (.bind (prime_iff.mpr r) (Flow.VM.execution_iff.mp history))⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegexpFlagRealm.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegexpFlagRealm.PairFlow
