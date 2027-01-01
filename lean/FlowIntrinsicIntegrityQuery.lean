import FlowIntrinsicIntegrityRead
import FlowIntrinsicChecks

/-!
These tests have primitive receivers or extensible ordinary objects.
The latter allow an exact early return after [[IsExtensible]], even
for a generalized operation that updates the heap. No own key order or
descriptor traversal is assumed. The plan leaves a negative object
answer outside this shortcut and makes no claim for that case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicIntegrityComposition
open Objects IntrinsicIntegrity IntrinsicPlans
open IntrinsicOwn (Reads HasSlot Published slot)
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.ObjectEffect (normal lift normal_iff)
open Objects.Integrity (Ops ordinary)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i gl j : ObjectId}
  {k : Key} {v x : V} {p : IntrinsicIntegrity.Program} {subj : Subject}
  {api : API} {usage : Use} {ops : Ops S} {b : Bool}

def query (ops : Ops S) (api : API) : V → Code S V
  | .object i => normal (lift (fun h => ops.extensible h i)) fun yes =>
    if yes then .done (flag (api.answer true))
    else .blocked "integrity query outside the extensible-object fragment"
  | .primitive _ | .symbol _ => .done (flag (api.answer false))

theorem shortcut (yes : ops.extensible h i = some (.normal true,t)) (api : API) :
    Trace (query ops api (.object i)) h (flag (api.answer true)) t ∧
      api.exec ops h (.object i) = some (.normal (flag (api.answer true)),t) := by
  refine ⟨trace_iff.mpr ?_,stop yes api⟩
  rw [query,normal_iff]
  exact ⟨true,t,Runs.action_iff.mpr yes,.done⟩

theorem abrupt {result : Objects.Completion Bool} (stuck : ∀ b, result ≠ .normal b)
    (step : ops.extensible h i = some (result,u)) :
    ¬ Trace (query ops api (.object i)) h v t := by
  intro ran
  obtain ⟨b,_,got,_⟩ := normal_iff.mp (trace_iff.mp ran)
  have pair := Option.some.inj (step.symm.trans (Runs.action_iff.mp got))
  exact stuck b (congrArg Prod.fst pair)

theorem witness (api : API) (live : Live h v) :
    ∃ x, Runs system (query ordinary api v) h x h ∧
      api.exec ordinary h v = some (.normal x,h) := by
  cases v with
  | primitive d => exact ⟨_,.done,primitive ordinary h api d⟩
  | symbol id => exact ⟨_,.done,symbol ordinary h api id⟩
  | object i =>
    obtain ⟨trace,answer⟩ := shortcut (Open.extensible live) api
    exact ⟨_,trace_iff.mp trace,answer⟩

theorem query_iff (live : Live h v) : Runs system (query ordinary api v) h x t ↔
    api.exec ordinary h v = some (.normal x,h) ∧ h = t := by
  obtain ⟨y,run,seen⟩ := witness api live
  constructor
  · intro result
    obtain ⟨rfl,rfl⟩ := deterministic run result
    exact ⟨seen,rfl⟩
  · rintro ⟨same,rfl⟩
    cases Option.some.inj (seen.symm.trans same)
    exact run

def checkFlag (api : API) (v : V) (answer : Bool) : Code S Unit :=
  expect (query ordinary api v) (flag answer)

theorem flag_checked (live : Live h v) (api : API) (b : Bool) :
    Checks h (checkFlag api v b) (api.exec ordinary h v = some (.normal (flag b),h)) :=
  Checks.actual fun {_} => query_iff live

end JsProof.Test262.IntrinsicIntegrityComposition
