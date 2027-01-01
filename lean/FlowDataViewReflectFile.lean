import FlowDataViewReflectInspect

/-!
A complete reflection trace starts at the projected pristine heap.
The constructor runs under each admissible resource decision and
the callback flag is checked after its outcome. Host authorization
remains bound to the parsed program independently of strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewReflectComposition
open Objects Objects.DataViews Objects.DataViews.Construction Flow.Linear DataViewConstruct
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
variable {p : DataViewConstruct.Program} {h t : State} {resource strict host : Bool}
  {out : Except Fault Construction.View}


def reviewResult (p : DataViewConstruct.Program) (resource : Bool)
    (x : Except Fault Construction.View) : Code State (Except Fault Construction.View) :=
  (inspect p resource x).bind fun yes =>
    insist yes (.read fun h => insist (flag p h) (.done x))

def program (p : DataViewConstruct.Program) (resource : Bool) :
    Code State (Except Fault Construction.View) :=
  (build p resource).bind (reviewResult p resource)

theorem review_iff {x : Except Fault Construction.View} :
    Trace (reviewResult p resource x) h out t ↔
    assertion p resource (x,h) = true ∧ flag p h = true ∧ x = out ∧ h = t := by
  rw [Trace,trace_iff,reviewResult,Flow.Linear.sequence,inspect_eq]
  cases assertion p resource (x,h) with
  | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | true =>
    change effect (insist (flag p h) (.done x)) h = some (out,t) ↔ _
    cases flag p h with
    | false => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.2.1⟩
    | true =>
      change some (x,h) = some (out,t) ↔ _
      rw [Option.some.injEq,Prod.mk.injEq]
      exact ⟨fun ok => ⟨rfl,rfl,ok⟩,fun ok => ok.2.2⟩

theorem program_iff :
    Trace (program p resource) p.heap out t ↔ Passed p resource (out,t) := by
  rw [Trace,program,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,started,checked⟩
    obtain ⟨ok,marked,rfl,rfl⟩ := review_iff.mp (Flow.VM.execution_iff.mpr checked)
    exact ⟨build_iff.mp (Flow.VM.execution_iff.mpr started),ok,marked⟩
  · intro ok
    exact ⟨out,t,Flow.VM.execution_iff.mp (build_iff.mpr ok.constructed),
      Flow.VM.execution_iff.mp (review_iff.mpr ⟨ok.assertionOK,ok.effect,rfl,rfl⟩)⟩

theorem canonical (ok : Trace (program p resource) p.heap out t) :
    execute p resource = (out,t) :=
  constructs_iff.mpr (program_iff.mp ok).constructed

def File (p : DataViewConstruct.Program) : Prop :=
  p.valid = true ∧ ∀ resource, ∃ out t, Trace (program p resource) p.heap out t

theorem file_iff : File p ↔ Verified p := by
  constructor
  · rintro ⟨valid,all⟩
    refine ⟨valid,reflect_intrinsic,new_target p.target,fun r => ?_⟩
    obtain ⟨out,t,ok⟩ := all r
    exact ⟨_,program_iff.mp ok⟩
  · intro done
    refine ⟨done.allowed,fun r => ?_⟩
    obtain ⟨⟨out,t⟩,ok⟩ := done.all r
    exact ⟨out,t,program_iff.mpr ok⟩

theorem check_iff : check p = true ↔ File p := verified_iff.trans file_iff.symm

def Pass (host strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.host = host ∧ File p

theorem pass_iff {effective : String} :
    Pass host strict effective ↔ DataViewConstruct.Pass host strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,lexed,read,helper,done⟩
    exact ⟨a,b,ts,p,lexed,read,helper,file_iff.mp done⟩
  · rintro ⟨a,b,ts,p,lexed,read,helper,done⟩
    exact ⟨a,b,ts,p,lexed,read,helper,file_iff.mpr done⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some p)
    (uses : p.host = host) (ok : check p = true)
    (strict : Bool) : Pass host strict (script strict src) :=
  ⟨a,b,ts,p,lexedWith _ bind comment tokens strict,parsed,uses,check_iff.mp ok⟩

end JsProof.Test262.DataViewReflectComposition
