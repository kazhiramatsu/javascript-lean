import FlowClassStringPatternSource

/-! Pattern creation allocates the instance and its internal matching
    context. Only the fallback converts the receiver to a string before
    invoking the symbol method. A literal or saved pattern gets it as-is. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

def allocate (pat : RegExpSyntax.Literal) : Code Instance :=
  (RegExpArray.ArrayFlow.create pat).bind fun c => .done ⟨c,pat.flags⟩

theorem allocate_iff {pat h r t} :
    Runs machine (allocate pat) h r t ↔ Created pat h r t := by
  rw [Flow.Linear.runs_iff,allocate,sequence,RegExpArray.ArrayFlow.create_effect]
  change some (create pat h) = some (r,t) ↔ _
  constructor
  · intro eq
    have made := created pat h
    rw [Option.some.inj eq] at made
    exact made
  exact fun made => congrArg some made.ran

def fallbackPlan (m : Method) (recv : V) (d : Datum) : OutcomeCode V :=
  (convert recv).bind fun s =>
  (sourceOf d).bind fun p =>
  (parseText p).bind fun pat =>
  (allocate pat).bind fun r =>
    invokePlan m r (.primitive (.text s))

theorem fallback_iff {m recv d h out t} :
    Runs machine (fallbackPlan m recv d) h out t ↔ Fallback m h recv d (out,t) := by
  rw [fallbackPlan,Runs.bind_iff]
  constructor
  · rintro ⟨s,u,first,tail⟩
    obtain ⟨p,v,second,tail⟩ := Runs.bind_iff.mp tail
    obtain ⟨pat,w,parsed,next⟩ := Runs.bind_iff.mp tail
    obtain ⟨comp,rfl⟩ := parse_iff.mp parsed
    obtain ⟨r,z,alloc,call⟩ := Runs.bind_iff.mp next
    exact ⟨s,u,p,_,pat,r,z,convert_iff.mp first,source_iff.mp second,
      comp,allocate_iff.mp alloc,invoked_iff.mp call⟩
  rintro ⟨s,u,p,v,pat,r,z,first,second,comp,alloc,call⟩
  exact ⟨s,u,convert_iff.mpr first,.bind (source_iff.mpr second)
    (.bind (parse_iff.mpr ⟨comp,rfl⟩) (.bind (allocate_iff.mpr alloc) (invoked_iff.mpr call)))⟩

def evaluate (m : Method) (prior : Option Instance) (recv : V) : Pattern → OutcomeCode V
  | .literal pat => (allocate pat).bind fun r => invokePlan m r recv
  | .localVar => fetch prior fun r => invokePlan m r recv
  | .primitive d => fallbackPlan m recv d
  | .declared _ => fallbackPlan m recv .undef

theorem evaluate_iff {m prior recv p h out t} :
    Runs machine (evaluate m prior recv p) h out t ↔ Performed m prior h recv p (out,t) := by
  constructor
  · intro ran
    cases p with
    | literal pat =>
      obtain ⟨r,u,made,call⟩ := Runs.bind_iff.mp ran
      exact .literal (allocate_iff.mp made) (invoked_iff.mp call)
    | localVar =>
      cases prior with
      | none => cases ran
      | some r => exact .localVar rfl (invoked_iff.mp ran)
    | primitive => exact .primitive (fallback_iff.mp ran)
    | declared name => exact .declared (uninitialized name) (fallback_iff.mp ran)
  intro seen
  cases seen with
  | literal made call => exact .bind (allocate_iff.mpr made) (invoked_iff.mpr call)
  | localVar prior call => rw [evaluate,prior]; exact invoked_iff.mpr call
  | primitive call | declared _ call => exact fallback_iff.mpr call

end JsProof.Test262.StringPattern.PatternFlow
