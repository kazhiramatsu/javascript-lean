import FlowClassDataProbe

/-! All property keys support the same destructive write probe.
    Membership in for-in is a separate test and excludes symbols. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DataProbe
open Objects (Heap Object Key ObjectId)
open Linear (Code effect fetch insist)
open Linear.Commands (receipt)
open Test262.CopyScripts (probe)

variable {S : Type}

def mutate (id : ObjectId) (o : Object) (k : Key) (old sample : Objects.Value) :
    Code (Heap S) Unit :=
  let changed := o.put k (.fresh sample)
  let restored := changed.put k (.fresh old)
  (replace id changed).bind fun _ =>
  (replace id restored).bind fun _ =>
  replace id (restored.erase k)

theorem mutate_effect (id o k old sample) (h : Heap S) :
    effect (mutate id o k old sample) h = some (receipt (probe h id o k old sample)) := by rfl

def examine (id : ObjectId) (k : Key) (old sample : Objects.Value) :
    Code (Heap S) Unit :=
  .read fun h => fetch (h.node id) fun o =>
    insist (decide (o.own k = some (Objects.Descriptor.fresh old))) (mutate id o k old sample)

theorem examine_effect (id k old sample) (h : Heap S) :
    effect (examine id k old sample) h = (do
      let o : Object ← h.node id
      guard (decide (o.own k = some (Objects.Descriptor.fresh old)))
      return probe h id o k old sample).map receipt := by
  rw [examine,effect]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases decide (o.own k = some (Objects.Descriptor.fresh old)) <;> rfl

theorem string_probe (id name old sample) (h : Heap S) :
    effect (examine id (.string name) old sample) h = effect (check id name old sample) h := by
  rw [examine_effect,check_effect,Test262.CopyScripts.verify]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    by_cases eq : o.own (.string name) = some (Objects.Descriptor.fresh old)
    · rw [decide_eq_true eq,ite_eq_left eq]; rfl
    · rw [decide_eq_false eq,ite_eq_right eq]; rfl

end JsProof.Flow.DataProbe
