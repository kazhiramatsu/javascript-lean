import FlowArrayFromBuildCreate

/-! Handle the array fallback, the intrinsic Object constructor and
the custom constructor separately. The normal phase delivers the actual
receiver on the heap immediately before the helper's destructive probe. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open Flow.FromPlan (Port Models target arrayTarget success)

def construct (p : IteratorBuild.Program) (c : V) (size : Option Nat) :
    Code Memory (Objects.Completion ObjectId) :=
  if c = .primitive .null then insist size.isNone (arrayTarget Id.arrayProto none)
  else if c = .object Id.objectCtor then
    insist size.isNone <| .read fun h =>
      let (i,t) := h.allocate plain
      .write t (.done (.normal i))
  else insist (decide (c = .object Id.ctor)) (custom p size)

theorem construct_effect (p : IteratorBuild.Program) (c : V) (size : Option Nat) (h : Memory) :
    effect (construct p c size) h = IteratorBuild.construct p h c size := by
  rw [construct,IteratorBuild.construct]
  by_cases fallback : c = .primitive .null
  · rw [ite_eq_left fallback,ite_eq_left fallback,Flow.Linear.test,
      Flow.FromPlan.array_target]
  rw [ite_eq_right fallback,ite_eq_right fallback]
  by_cases intrinsic : c = .object Id.objectCtor
  · rw [ite_eq_left intrinsic,ite_eq_left intrinsic,Flow.Linear.test]
    rfl
  rw [ite_eq_right intrinsic,ite_eq_right intrinsic,Flow.Linear.test,custom_effect]

def port (p : IteratorBuild.Program) : Port State :=
  target (hooks p) (construct p) p.arrayResult

theorem models (p : IteratorBuild.Program) : Models (port p) (ops p) :=
  Flow.FromPlan.models (hooks p) (construct p) p.arrayResult (IteratorBuild.construct p)
    (construct_effect p)

def build (p : IteratorBuild.Program) : Code Memory ObjectId :=
  (success (port p) p.context (ops p) 160).bind fun i =>
    .read fun t => require (t.extra.unsupported = false) (.done i)

theorem build_iff :
    Runs machine (build p) (initial p) i t ↔
      p.build = some ⟨.complete,.normal (.object i),t⟩ ∧ Built p i t := by
  rw [build,Runs.bind_iff]
  constructor
  · rintro ⟨j,mid,start,ok⟩
    rw [Runs.read_iff,Flow.Linear.require_iff] at ok
    obtain ⟨support,done⟩ := ok
    cases done
    exact ⟨(Flow.FromPlan.success_iff (models p)).mp start,
      Flow.FromPlan.completed (models p) start,support⟩
  · rintro ⟨hit,ok⟩
    exact ⟨i,t,(Flow.FromPlan.success_iff (models p)).mpr hit,
      Runs.read_iff.mpr (Flow.Linear.require_iff.mpr ⟨ok.supported,.done⟩)⟩

end JsProof.Test262.IteratorBuildComposition
