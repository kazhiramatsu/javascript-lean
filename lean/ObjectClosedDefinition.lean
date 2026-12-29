import ObjectIntegrityMutation
import ObjectIntegrityOrdinary
import ObjectDefineProperty

/-! Rejection on a non-extensible ordinary target depends on the
post-conversion heap. Effects of key and descriptor conversion are
not rolled back. Object and Reflect use the same rejection relation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.ClosedDefinition

variable {S : Type} {hooks : Hooks S} {h t : Heap S} {i fuel : Nat}
  {o : Object} {k : Key} {attrs : Value} {d : Fields}

theorem prevent (hit : h.node i = some o) :
    Integrity.Mutation.run Integrity.ordinary h i .prevent =
      some (.normal (.object i),h.setNode i (Integrity.close o)) := by
  unfold Integrity.Mutation.run Integrity.ordinary
  dsimp only
  rw [hit]
  rfl

theorem denied (closed : o.extensible = false) (missing : o.own k = none)
    (d : Fields) : ¬ ∃ updated, Applied o k d updated := by
  apply rejected_iff.mp
  unfold define validate
  rw [closed,missing]
  cases d.valid <;> rfl

theorem after (converted : toDescriptor hooks h fuel attrs = some (.normal d,t))
    (node : t.node i = some o) (closed : o.extensible = false)
    (missing : o.own k = none) (m : Method) :
    defineProperty m hooks h fuel (.object i) k attrs = some (m.result i false,t) := by
  rw [after_conversion converted]
  exact applyOne_iff.mpr (.reject node (denied closed missing d))

theorem both (converted : toDescriptor hooks h fuel attrs = some (.normal d,t))
    (node : t.node i = some o) (closed : o.extensible = false) (missing : o.own k = none) :
    defineProperty .object hooks h fuel (.object i) k attrs = some (.typeError,t) ∧
    defineProperty .reflect hooks h fuel (.object i) k attrs = some (.normal (.primitive (.flag false)),t) :=
  ⟨after converted node closed missing .object,after converted node closed missing .reflect⟩

end JsProof.Objects.Properties.ClosedDefinition
