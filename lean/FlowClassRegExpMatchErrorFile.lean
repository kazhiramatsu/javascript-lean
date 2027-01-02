import FlowClassRegExpSiteCatch

/-! Trace the entire script. The post-throw observer may change the heap
    once more. Its final heap and the earlier failure heap remain separate. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (sequence machine)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatch (Site Pattern regular literalId initial literal borrowedBase)
open RegExpMatch.SpeciesFlow (badGetter raised record record_result set_effect register register_effect
  flags define_flags reserve snapshot execute_iff fails)
open RegExpMatchReject (put)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open StringFlags.FlagFlow (definePlan define_effect)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V)

def Trace (p : Program) (u : World) : Prop :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (code p) initial)
    (Flow.VM.start (.done ()) r) ∧ r.heap = u

theorem trace_iff {p u} : Trace p u ↔
    ∃ s arg c t, prepare p.input = some (s,arg) ∧ s.Executed build arg (c,t) ∧
      StringIterationError.Observed p.harness t (erase c) u := by
  constructor
  · rintro ⟨r,exec,rfl⟩
    obtain ⟨⟨s,arg⟩,y,built,run⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp exec)
    obtain ⟨made,rfl⟩ := prepare_iff.mp built
    obtain ⟨_,called,rfl⟩ := heapCell.frame.mp run
    obtain ⟨c,t,ran,seen⟩ := Runs.bind_iff.mp called
    exact ⟨s,arg,c,t,made,(execute_iff fails).mp ran,expect_iff.mp seen⟩
  rintro ⟨s,arg,c,t,made,ran,seen⟩
  exact ⟨{s.realm with heap := u},Flow.VM.execution_iff.mpr
    (.bind (prepare_iff.mpr ⟨made,rfl⟩)
      (heapCell.frame.mpr ⟨u,.bind ((execute_iff fails).mpr ran) (expect_iff.mpr seen),rfl⟩)),rfl⟩

def Complete (p : Program) : Prop := ∃ u, Trace p u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,exec⟩
    obtain ⟨s,arg,c,t,x,y,z⟩ := trace_iff.mp exec
    exact ⟨s,arg,c,t,u,x,y,z⟩
  rintro ⟨s,arg,c,t,u,x,y,z⟩
  exact ⟨u,trace_iff.mpr ⟨s,arg,c,t,x,y,z⟩⟩

theorem abrupt {p} (ran : Complete p) :
    ∃ s arg c t, prepare p.input = some (s,arg) ∧
      Runs machine (RegExpMatch.SpeciesFlow.execute s RegExpMatch.SpeciesFlow.fail build arg)
        s.realm.heap c t ∧ (c = .typeError ∨ ∃ e, c = .throwValue (.object e)) := by
  obtain ⟨s,arg,c,t,made,hit,fail⟩ := (complete_iff.mp ran).abrupt
  exact ⟨s,arg,c,t,made,(execute_iff fails).mpr hit,fail⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpMatchScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatchError.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpMatchError.ErrorFlow
