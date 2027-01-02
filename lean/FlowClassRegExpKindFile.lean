import FlowClassRegExpKindTrace

/-! One execution creates the target, then evaluates every observation
    in that target's realm without replacing the intermediate store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpKind.KindFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringFlags (Realm)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpModifier (Source Entered entered)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (check check_effect checked path path_effect resolves)
open PrimitiveDispatch (Mode capable fresh)
open RegExpInvalid (harnessName)

def program (x : Target) (qs : List Query) : Plan Unit :=
  (prepare x).bind fun r => heapCell.embed (Flow.Series.compile (inspectPlan r) qs)

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (program p.target p.queries) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨_,ran⟩
    rw [Flow.VM.execution_iff,program,Runs.bind_iff] at ran
    obtain ⟨r,u,one,more⟩ := ran
    obtain ⟨made,eq⟩ := produces one
    obtain ⟨t,rest,_⟩ := heapCell.frame.mp more
    change Runs machine _ u.heap () t at rest
    rw [eq] at rest
    exact ⟨r,made,(trace_iff.mp (Flow.VM.execution_iff.mpr rest)).1⟩
  rintro ⟨r,made,all⟩
  obtain ⟨u,one⟩ := prepared_iff.mpr made
  have eq := (produces one).2
  refine ⟨_,Flow.VM.execution_iff.mpr (.bind one (heapCell.frame.mpr ⟨r.heap,?_,rfl⟩))⟩
  change Runs machine _ u.heap () r.heap
  rw [eq]
  exact Flow.VM.execution_iff.mp (trace_iff.mpr ⟨all,rfl⟩)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpKind.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpKind.KindFlow
