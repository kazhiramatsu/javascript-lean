import Test262DescriptorRecovery

/-! A kind change preserves the two common attributes and the key's
position. The getter and setter keys exist on the first descriptor
object, even if their corresponding internal slots are undefined.
They are absent on the subsequent data descriptor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSnapshot
open Objects
open Objects.Properties (Field Applied)
open DescriptorScripts (attributes methodValue boolean)
variable {k : Key} {o : Object} {g s : Option ObjectId} {e : Bool}

theorem transition (seen : o.own k = some (.accessor g s e true)) (v : Objects.Value) :
    ∃ t, Applied o k {value := some v} t ∧ t.own k = some (.data v false e true) ∧
      t.creationOrder = o.creationOrder ∧ (∀ q, q ≠ k → t.own q = o.own q) := by
  let next := Objects.Properties.install o k (.data v false e true)
  have applied : Applied o k {value := some v} next := by
    refine ⟨.data v false e true,Objects.Properties.validate_iff.mp ?_,rfl⟩
    rw [seen];rfl
  have order := applied.ordered
  rw [seen] at order
  exact ⟨_,applied,Objects.Properties.install_own ..,order,applied.frame.2.2⟩

theorem locked (seen : o.own k = some (.accessor g s e false)) (v : Objects.Value) :
    ¬ ∃ t, Applied o k {value := some v} t := by
  apply Objects.Properties.rejected_iff.mp
  rw [Objects.Properties.define,seen]
  cases e <;> rfl

theorem accessor_view (g s : Option ObjectId) (e c : Bool) :
    let d := attributes (.accessor g s e c)
    d.own Field.getter.key = some (.fresh (methodValue g)) ∧
    d.own Field.setter.key = some (.fresh (methodValue s)) ∧
    d.own Field.value.key = none ∧ d.own Field.writable.key = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem data_view (v : Objects.Value) (w e c : Bool) :
    let d := attributes (.data v w e c)
    d.own Field.value.key = some (.fresh v) ∧
    d.own Field.writable.key = some (.fresh (boolean w)) ∧
    d.own Field.getter.key = none ∧ d.own Field.setter.key = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.DescriptorSnapshot
