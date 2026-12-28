import ObjectArrayCallbackSchedule

/-!
Schedule-independent sparse array invocation. A successful schedule
refines the ordinary callback evaluator with enough fuel. Neither a
bad schedule nor a missing operation can manufacture a result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.Gap
open Values

variable {S : Type}

def run (ops : Ops S) (h : Heap S) (r : Request) (schedule : List Nat) :
    Option (Outcome S Value) := do
  let (.normal q,t) ← prepare ops h r | none
  path q t q.begin 0 schedule

def Replayed (ops : Ops S) (h : Heap S) (r : Request) (z : Outcome S Value) :=
  ∃ tr, Executes ops h r tr ∧ (tr.result,tr.heap) = z

variable {ops : Ops S} {h : Heap S} {r : Request} {z other : Outcome S Value}
  {schedule alternative : List Nat}

theorem run_sound (prepared : ∀ q t, prepare ops h r = some (.normal q,t) → ordinary q.ops)
    (ok : run ops h r schedule = some z) : Replayed ops h r z := by
  obtain ⟨⟨result,t⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal q =>
    obtain ⟨tr,steps,eq⟩ := path_sound (prepared q t start) rest
    exact ⟨tr,.ready start steps,eq⟩
  | _ => cases rest

theorem unabridged (proof : Replayed ops h r z) :
    ∃ fuel, ∀ n, fuel ≤ n → ArrayCallback.invoke ops h r n = some z := by
  obtain ⟨tr,exec,eq⟩ := proof
  exact ⟨tr.events.length,fun _ bound => invoke_iff.mpr ⟨tr,exec,bound,eq⟩⟩

theorem agreement (proof : Replayed ops h r z)
    (normal : Replayed ops h r other) : z = other := by
  obtain ⟨a,x,rfl⟩ := proof
  obtain ⟨b,y,rfl⟩ := normal
  rw [x.deterministic y]

theorem schedule_independent
    (prepared : ∀ q t, prepare ops h r = some (.normal q,t) → ordinary q.ops)
    (a : run ops h r schedule = some z)
    (b : run ops h r alternative = some other) : z = other :=
  agreement (run_sound prepared a) (run_sound prepared b)

end JsProof.Objects.ArrayCallback.Gap
