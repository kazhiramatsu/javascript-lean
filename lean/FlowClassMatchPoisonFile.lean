import FlowClassMatchPoisonObserve

/-! The effective source admits exactly the executions with a successful species replacement and dormant getter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchPoison.PoisonFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal)
open RegExpMatch.SpeciesFlow (Handler Handles startWith register direct Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringFlags.FlagFlow (definePlan define_effect)
open RegExpFlags (Flag)
open RegExpCoercion.CoerceFlow (native native_iff)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {site : Site Return} {h t : World} {i : ObjectId}
  {f : Flag} {q : RegExpMatchAll.Result}

def Trace (p : Program) (h : World) : Prop :=
  Returned (startWith p.source (register p.source.pattern p.produce)) callback construct
    (.primitive (.text p.subject)) (observe p) h

theorem trace_iff : Trace p h ↔ ∃ site q, begin p = some site ∧
    site.Executed construct (.primitive (.text p.subject)) (.normal q,h) ∧ Recorded p site q h := by
  rw [Trace,returned_iff (direct _ _) handles]
  constructor
  · rintro ⟨site,q,u,made,called,tested⟩
    obtain ⟨seen,rfl⟩ := observed.mp tested
    exact ⟨site,q,made,called,seen⟩
  rintro ⟨site,q,made,called,seen⟩
  exact ⟨site,q,h,made,called,observed.mpr ⟨seen,rfl⟩⟩

def Complete (p : Program) : Prop :=
  p.source.valid = true ∧ p.produce.literal.valid = true ∧ ∃ h, Trace p h

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨a,b,h,ran⟩
    obtain ⟨u,q,ok⟩ := trace_iff.mp ran
    exact ⟨a,b,u,q,h,ok⟩
  rintro ⟨a,b,u,q,h,ok⟩
  exact ⟨a,b,h,trace_iff.mpr ⟨u,q,ok⟩⟩

theorem checked_iff : Complete p ↔ check p = true := by
  refine ⟨fun ok => ?_,fun ok => complete_iff.mpr (verified ok)⟩
  obtain ⟨a,b,u,r,w,began,ran,seen⟩ := complete_iff.mp ok
  rw [check,a,b,execute,began,Option.bind_eq_bind,Option.bind_some,
    RegExpMatch.SpeciesFlow.executed_iff.mp ran,Option.bind_eq_bind,Option.bind_some]
  exact normal_iff.mpr seen

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpMatchScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatchPoison.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpMatchPoison.PoisonFlow
