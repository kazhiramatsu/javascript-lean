import FlowClassStringRegExpGuard

/-! A block extends the matcher table at allocation time. Only heap effects cross the boundary of its string predicate. Both components persist across the whole file. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRegExp.RegExpFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State getter matchKey)
open StringScripts.StringFlow (Code standard standard_models assertResult assert_effect observed_iff)
open DescriptorFlow (attributesPlan attributes_effect defineAt installed_iff)
open StringGuard.GuardFlow (literal literal_effect heap)

def command (b : Block) : Flow.Linear.Code Realm Unit :=
  (expectTrue b.method.guarded).bind fun _ =>
  (literal b.source).bind fun i => .read fun t =>
    heap.embed (observe t.slots i b)

theorem command_iff {b r final} :
    Flow.Runs machine (command b) r () final ↔ Step r b final := by
  rw [command,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,r0,guarded,next⟩
    obtain ⟨ok,same⟩ := (Confirms.test ..).run.mp guarded
    subst r0
    obtain ⟨i,t,init,body⟩ := Flow.Runs.bind_iff.mp next
    rw [Flow.Linear.runs_iff,literal_effect,Option.some.injEq] at init
    obtain ⟨u,seen,rfl⟩ := heap.frame.mp (Flow.Runs.read_iff.mp body)
    obtain ⟨a,out,changed,ran,events,checked,rfl⟩ := observe_iff.mp seen
    have freshNode := fresh r b.source
    rw [init] at freshNode
    unfold Step
    rw [init]
    exact ⟨ok,freshNode.1,freshNode.2,a,out,changed,ran,events,checked,rfl⟩
  intro step
  unfold Step at step
  rcases step with ⟨ok,_,_,a,out,changed,ran,events,checked,rfl⟩
  exact ⟨_,_,(Confirms.test ..).run.mpr ⟨ok,rfl⟩,Flow.Runs.bind_iff.mpr
    ⟨_,_,Flow.Linear.runs_iff.mpr (literal_effect b.source r),
      Flow.Runs.read_iff.mpr (heap.frame.mpr
        ⟨out.heap,observe_iff.mpr ⟨a,out,changed,ran,events,checked,rfl⟩,rfl⟩)⟩⟩

theorem program_iff {h xs t} : Flow.Runs machine (Flow.Series.compile command xs) h () t ↔
    Runs h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (command_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,command_iff.mpr one,ih.mpr tail⟩

def Complete (p : Program) : Prop :=
  StringSearch.library.Specified ∧ p.isEmpty = false ∧ ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨lib,ne,t,exec⟩ => ⟨lib,ne,t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨lib,ne,t,runs⟩ => ⟨lib,ne,t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringRegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringRegExp.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringRegExp.RegExpFlow
