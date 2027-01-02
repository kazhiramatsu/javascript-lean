import FlowTypedSetGatePort
import FlowTypedCtorNewData

/-! Verify the failing phase, effect sequence and exception identity.
Prepare each present view from its own column and keep the full
concrete brand/length contract for every reachable or hypothetical heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGateComposition
open TypedSetGate
open Objects.TypedArrays (Element Capacity)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open TypedArrayStates (Layout targetId target bufferId)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedSetGate.Program} {k : Family} {c : Call}
  {f : Factory} {e : Element} {z : End State}
open TypedTransferPlans (ready observe_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
open Objects.TypedArrays.Transfer (branded inspect)
variable {claim : Claim}

theorem accepts_iff : accepts z claim = true ↔ Observed z claim := by
  refine ⟨observed,?_⟩
  intro ok
  cases ok with
  | typeError s clean => exact decide_eq_true ⟨s,clean⟩
  | rangeError s clean => exact decide_eq_true ⟨s,clean⟩
  | test id status found => rw [accepts,id]; exact decide_eq_true ⟨status,found⟩

def Geometry (k : Family) (c : Call) (e : Element) (f : Factory) :=
  Linked (layout c.initial e f) (.live (c.initial.length*e.bytes)) ∧
  (Id.typedSrc ≠ targetId ∧ secondary ≠ bufferId) ∧
  Initialized (sample k c.initial) e f ∧
  (∀ ys, c.source.typedCells = some ys → Initialized (sample k ys) e f) ∧
  (∀ i, (ops k c).has i = branded (slots c e f) i) ∧
  ∀ h i, (ops k c).info h i = inspect (slots c e f) (load c e) i

theorem geometry_iff : Geometry k c e f ↔ Represents k c e f := by
  rw [Geometry,linked_iff,initialized_iff]
  constructor
  · rintro ⟨m,s,t,u,b,r⟩
    exact ⟨m,s,t,fun ys hit => initialized_iff.mp (u ys hit),b,r⟩
  · intro ok
    exact ⟨ok.linked,ok.separate,ok.targetReady,
      fun ys hit => initialized_iff.mpr (ok.sourceReady ys hit),ok.brand,ok.observed⟩

def observe (cfg : Setup) (c : Call) (z : End State) : Code Unit Unit :=
  (expect (StatusOK cfg c z)).bind fun _ => expect (accepts z c.expect = true)

def run (p : TypedSetGate.Program) (n : Nat) (c : Call) : Code Unit Unit :=
  (TypedTransferPlans.run port c.context (ops p.family c)
    (initial p.setup c.source) .start n).bind (observe p.setup c)

theorem run_iff :
    (ready (fun n => run p n c) ∧ Geometry p.family c e f) ↔
      Completed p.family p.setup e f c := by
  unfold ready run
  rw [observe_iff (models p.family c),geometry_iff]
  have obs (z : End State) : Trace (observe p.setup c z) () () () ↔
      StatusOK p.setup c z ∧ Observed z c.expect := by
    rw [observe,followed,expect_iff,expect_iff,accepts_iff]
  constructor
  · rintro ⟨⟨z,r,t⟩,g⟩
    exact ⟨g,z,r,(obs z).mp t⟩
  · rintro ⟨g,z,r,t⟩
    exact ⟨⟨z,r,(obs z).mpr t⟩,g⟩

end JsProof.Test262.TypedSetGateComposition
