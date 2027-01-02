import FlowTypedStaticGatePorts
import FlowTypedCtorNewData

/-! Resolve the inherited and intrinsic methods in the initial realm.
A call then runs on the current heap. The final guards compare phase,
ordered effects, exception identity and the unchanged heap for invalid
map functions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGateComposition
open TypedStaticGate
open Objects.TypedArrays.Static (Phase End)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedStaticGate.Program} {c : Call} {n : Nat}
open TypedArrayFactoryComposition (followed)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
open Flow.TypedSequence (drive tick)
open Flow.Linear (require_iff)
open GeneratorMeta (key)
variable {m : Method} {src : Source}

def method (src : Source) (m : Method) : Code Unit Unit :=
  let h := initial src
  let found := fun i => executeAt
    (TypedIntrinsic.read (call src) i (key m.name) h.nodes.length) h (.normal (.object m.id)) h
  (found Id.typed).bind fun _ =>
    (found Id.intrinsic).bind fun _ =>
      (expect (callable h m.id = true)).bind fun _ => expect (ctor h m.id = false)

theorem method_iff : Trace (method src m) () () () ↔ m.Resolved src := by
  rw [method,followed,followed,followed,expect_iff,expect_iff,executeAt_iff,executeAt_iff,
    Trace,Trace,Flow.VM.execution_iff,Flow.VM.execution_iff,
    TypedIntrinsic.read_iff,TypedIntrinsic.read_iff]
  rfl

def post (p : TypedStaticGate.Program) (c : Call) (h t : Memory)
    (result : Phase × Objects.Completion V) : Code Memory Unit :=
  require (result.1 = (predicted p c).1) <|
    require (t.extra.log = (predicted p c).2) <|
      require (t.extra.bad = false) <|
        require (p.input = .count → t = h) <|
          require (thrown c.testError ⟨result.1,result.2,t⟩ = true) (.done ())

def step (p : TypedStaticGate.Program) (c : Call) (fuel : Nat) : Code Memory Unit :=
  .read fun h =>
    (drive (tick (port p) (c.context p) (ops p)) fuel .start).bind fun result =>
      .read fun t => post p c h t result

theorem step_iff :
    (∃ fuel, Trace (step p c fuel) h () t) ↔
      ∃ out, TypedStaticGate.Checked p h c out ∧ out.heap = t := by
  constructor
  · rintro ⟨fuel,run⟩
    rw [Trace,Flow.VM.execution_iff,step] at run
    cases run with
    | read run =>
      obtain ⟨⟨site,status⟩,u,body,verify⟩ := Runs.bind_iff.mp run
      cases verify with
      | read verify =>
        change Runs machine (post p c h u (site,status)) u () t at verify
        rw [post,require_iff,require_iff,require_iff,require_iff,require_iff,
          throws_iff] at verify
        obtain ⟨phase,events,supported,skip,caught,done⟩ := verify
        cases done
        exact ⟨⟨site,status,t⟩,⟨resolved _ _,(Flow.TypedSequence.static_iff (models p)).mp
          ⟨fuel,Flow.VM.execution_iff.mpr body⟩,phase,events,supported,skip,caught⟩,rfl⟩
  · rintro ⟨⟨site,status,u⟩,⟨_,stages,phase,events,supported,skip,caught⟩,rfl⟩
    obtain ⟨fuel,body⟩ := (Flow.TypedSequence.static_iff (models p)).mpr stages
    refine ⟨fuel,Flow.VM.execution_iff.mpr (.read (Runs.bind_iff.mpr
      ⟨(site,status),u,Flow.VM.execution_iff.mp body,.read ?_⟩))⟩
    change Runs machine (post p c h u (site,status)) u () u
    rw [post,require_iff,require_iff,require_iff,require_iff,require_iff,throws_iff]
    exact ⟨phase,events,supported,skip,caught,.done⟩

end JsProof.Test262.TypedStaticGateComposition
