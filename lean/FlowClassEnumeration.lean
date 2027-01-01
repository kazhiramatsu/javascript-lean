import FlowClassLinearScope
import ObjectEnumerateArray

/-! Allocate the dense result of a key enumeration. The allocation
    precedes updating the host's registry of array identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Enumeration
open Objects (Heap ObjectId)
open Linear (Code effect emit fetch sequence)

variable {S : Type}

def create (factory : Objects.Arrays.Factory S) (vs : List Objects.Value) :
    Code (Heap S) ObjectId :=
  fetch (Objects.Arrays.literal factory.prototype (vs.map some)) fun o =>
  (emit (fun h => h.allocate o)).bind fun id =>
  .read fun t => .write {t with extra := factory.brand id t.extra} (.done id)

theorem create_effect (factory : Objects.Arrays.Factory S) (vs h) :
    effect (create factory vs) h = Objects.Enumerate.create factory h vs := by
  rw [create,Objects.Enumerate.create]
  cases Objects.Arrays.literal factory.prototype (vs.map some) <;> rfl

theorem created {factory : Objects.Arrays.Factory S} {vs h id t} :
    Runs Linear.machine (create factory vs) h id t →
      Objects.Enumerate.Created factory h vs id t := by
  rw [Linear.runs_iff,create_effect]
  exact Objects.Enumerate.created

end JsProof.Flow.Enumeration
