import FlowClassRegExpSplitSiteRow

/-! Keep the final marker in the trace. The older judgment records only
    the resulting heap, so existentially hide the marker at this boundary. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitSpecies.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpResult.ResultFlow (assign_iff create_iff)
open RegExpArray.ArrayFlow (create)
open RegExpSplitSite (onHolder onReceiver)
open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)
open Values (Text)

theorem rows_iff {s m h rs t} :
    (∃ n, Runs machine (rows s m rs) h n t) ↔ Executed s m h rs t := by
  induction rs generalizing m h with
  | nil =>
    constructor
    · rintro ⟨_,done⟩
      cases done
      exact .nil
    intro ok
    cases ok
    exact ⟨_,.done⟩
  | cons r rs ih =>
    constructor
    · rintro ⟨n,ran⟩
      obtain ⟨_,_,head,tail⟩ := Runs.bind_iff.mp ran
      exact .cons (row_iff.mp head) (ih.mp ⟨n,tail⟩)
    intro ok
    cases ok with
    | cons head tail =>
      obtain ⟨n,rest⟩ := ih.mpr tail
      exact ⟨n,.bind (row_iff.mpr head) rest⟩

def code (p : Program) : Code Mark := (prepare p.src).bind fun s => rows s none p.rows

def Trace (p : Program) (n : Mark) (u : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (code p) initial) (Flow.VM.start (.done n) u)

theorem trace_iff {p u} :
    (∃ n, Trace p n u) ↔ ∃ s t, Began p.src s t ∧ Executed s none t p.rows u := by
  constructor
  · rintro ⟨n,ran⟩
    obtain ⟨s,t,made,rest⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp ran)
    exact ⟨s,t,prepare_iff.mp made,rows_iff.mp ⟨n,rest⟩⟩
  rintro ⟨s,t,made,ran⟩
  obtain ⟨n,rest⟩ := rows_iff.mpr ran
  exact ⟨n,Flow.VM.execution_iff.mpr (.bind (prepare_iff.mpr made) rest)⟩

def Complete (p : Program) : Prop := ∃ u n, Trace p n u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,exec⟩
    obtain ⟨s,t,made,ran⟩ := trace_iff.mp exec
    exact ⟨s,t,u,made,ran⟩
  rintro ⟨s,t,u,made,ran⟩
  exact ⟨u,trace_iff.mpr ⟨s,t,made,ran⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpSplitSpecies.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
