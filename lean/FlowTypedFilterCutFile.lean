import FlowTypedFilterCutDetach
import FlowTypedFilterCutShrink
import FlowTypedOwnDirect

/-! Keep the draft BigInt transfer paths separate from the normal
filter cases. The shrinking helper runs both variants for each visit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCutComposition
open TypedFilterCut
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect require)
open DataViewFlow (Trace)
variable {c : TypedFilterCut.Case} {a b : Snapshot} {e : Element} {le : Bool}
  {f : Factory} {fixed : Bool} {mem : Bytes} {area : TypedFilterCut.Area}
  {p : TypedFilterCut.Program}
open TypedFilterCut.Shrink
open Objects.ArrayCallback.Dense (ops request events)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFamily (Visits)

def BothViews :=
  let action := ops noCall 1 pureValue
  Flow.VM.Trace (Flow.Callback.Profile.machine action).expand
    (Flow.VM.start (Flow.Callback.Profile.execute action (request 0 1)) ⟨outer,[]⟩)
    (Flow.VM.start (.done (.ok .undef)) ⟨outer,(events 0 1 0 variants).reverse⟩)

theorem bothViews_iff : BothViews ↔ Iterated :=
  Flow.VM.execution_iff.trans (@Flow.Callback.Profile.executes_iff Unit (ops noCall 1 pureValue)
    (request 0 1) outer ⟨.normal .undef,outer,events 0 1 0 variants⟩)

def ShrinkVisits (p : TypedFilterCut.Program) (le : Bool) :=
  TypedOwnComposition.Direct p.c.family
    (fun k => expect (p.result.output k = p.c.expected k))
    (fun k => Configured k false le ∧ Configured k true le)

theorem shrinkVisits_iff :
    ShrinkVisits p le ↔ (∀ flags : Features, flags.direct = [.passthrough]) ∧
    ∀ half, Visits (fun k => p.result.output k = p.c.expected k ∧
      Prepared k false le ∧ Prepared k true le) (p.c.family.elements half) := by
  apply TypedOwnComposition.direct_iff
  intro k
  exact and_congr expect_iff (and_congr configured_iff configured_iff)

def Checked (area : TypedFilterCut.Area) (p : TypedFilterCut.Program) :=
  Binds area p ∧
    (p.c = .number → ∀ half k, k ∈ p.c.family.elements half →
      (floating k = true ↔ k ∈ TypedArrayFamily.floats half)) ∧
    (p.c ≠ .shrink → ∀ flags half le, DetachedVisits p flags half le) ∧
    (p.c = .shrink → BothViews ∧ ∀ le, ShrinkVisits p le)

theorem checked_iff : Checked area p ↔ Passed area p := by
  constructor
  · rintro ⟨bound,kind,detach,short⟩
    refine ⟨bound,kind,fun h flags half le => detachedVisits_iff.mp (detach h flags half le),?_⟩
    intro cut
    obtain ⟨seen,all⟩ := short cut
    exact ⟨bothViews_iff.mp seen,(shrinkVisits_iff.mp (all false)).1,
      fun half le => (shrinkVisits_iff.mp (all le)).2 half⟩
  · intro old
    refine ⟨old.matched,old.classification,
      fun h flags half le => detachedVisits_iff.mpr (old.detachment h flags half le),?_⟩
    intro cut
    obtain ⟨seen,roster,all⟩ := old.shrinking cut
    exact ⟨bothViews_iff.mpr seen,fun le => shrinkVisits_iff.mpr ⟨roster,fun half => all half le⟩⟩

def Pass (area : TypedFilterCut.Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Checked area p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass area strict effective ↔ TypedFilterCut.Pass area strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  pass_iff.mpr (TypedFilterCut.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedFilterCutComposition
