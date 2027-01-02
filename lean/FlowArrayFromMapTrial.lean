import FlowArrayFromMapCallback
import FlowArrayFromInspect

/-! Link the mapper subprogram to the generic machine's normal call
transition. A failed partial operation in the mapper cannot stand in
for a normal result. End each invocation with a read-only check list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMapComposition
open Flow.Linear (Code effect machine fetch require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open IteratorMap
open GeneratorMeta (V)
variable {p : IteratorMap.Program} {m : Bool} {b : Body} {h t : Memory} {xs : List Check}
  {i : ObjectId} {v w : V}

open Flow.FromPlan (Port Models lengthOf arrayTarget arrayDefine arrayLength)
open Objects.Iteration

def port (m : Bool) (b : Body) : Port State where
  length := lengthOf (hooks m b)
  construct _ := arrayTarget Id.arrayProto
  define := arrayDefine
  finish := arrayLength

theorem models (m : Bool) (b : Body) : Models (port m b) (ops m b) :=
  ⟨Flow.FromPlan.length_effect (hooks m b),fun _ => Flow.FromPlan.array_target Id.arrayProto,
    Flow.FromPlan.array_define,Flow.FromPlan.array_length⟩

theorem mapped_iff {self x k : V} :
    Runs machine (Flow.FromPlan.invoke (port m b) (ops m b)
      (.call (.object Id.mapper) self [x,k])) h (.normal v) t ↔
    Runs machine (apply m b self x k) h v t := by
  rw [Flow.FromPlan.invoke_iff (models m b),ArrayFrom.Invoked,ArrayFrom.call,
    Flow.Linear.runs_iff,apply_effect]
  change invoke m b Id.mapper self [x,k] h = _ ↔ _
  rw [invoke,ite_eq_right (fun q => (by decide : Id.mapper ≠ Id.opener) q.1),
    ite_eq_right (fun q => (by decide : Id.mapper ≠ Id.advance) q.1),ite_eq_left rfl]
  cases callback m b h self [x,k] with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some pair =>
    obtain ⟨x,t⟩ := pair
    rw [Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq]
    exact and_congr ⟨fun hit => by cases hit; rfl,fun hit => by cases hit; rfl⟩ Iff.rfl

def trial (m : Bool) (b : Body) (xs : List Check) : Code Memory Unit :=
  (Flow.FromPlan.success (port m b) b.context (ops m b) 40).bind fun i =>
    .read fun h => require (h.extra.unsupported = false) (Flow.Series.compile (test m b i) xs)

theorem inspection_iff :
    Runs machine (Flow.Series.compile (test m b i) xs) h () t ↔
      View.Observed ⟨m,b,i,h⟩ xs ∧ h = t :=
  Flow.FromPlan.inspect_iff (ok := fun h (a : Check) =>
    ∃ v, View.read ⟨m,b,i,h⟩ a.left = some v ∧ View.read ⟨m,b,i,h⟩ a.right = some v) test_iff

theorem trial_iff : Runs machine (trial m b xs) h () t ↔ Verified m b xs h t := by
  rw [trial,Runs.bind_iff]
  constructor
  · rintro ⟨id,u,ran,tested⟩
    rw [Runs.read_iff,Flow.Linear.require_iff,inspection_iff] at tested
    obtain ⟨ok,seen,rfl⟩ := tested
    exact ⟨id,(Flow.FromPlan.success_iff (models m b)).mp ran,
      Flow.FromPlan.completed (models m b) ran,ok,seen⟩
  · rintro ⟨id,ran,old⟩
    refine ⟨id,t,(Flow.FromPlan.success_iff (models m b)).mpr ran,?_⟩
    rw [Runs.read_iff,Flow.Linear.require_iff,inspection_iff]
    exact ⟨old.supported,old.observed,rfl⟩

end JsProof.Test262.IteratorMapComposition
