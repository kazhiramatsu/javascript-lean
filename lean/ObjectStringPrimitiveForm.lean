import ObjectStringForm

/-! Requirements on the codec alone suffice. Neither object lookup
nor user conversions, allocation or any effect on the surrounding
heap is needed, including in the exceptional Symbol case. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Form
open Values (Datum Text)
variable {S : Type}

theorem primitive {d : Datum} {s : Text} (m : Form) (h : Heap S)
    (ops : Ops S) (coercible : nullish (.primitive d) = false)
    (render : ops.codec.render d = some s) (valid : Text.Representable s) :
    Executes ops h (m.plan (.primitive d) [])
      ⟨.normal (m.answer s),h,[.text (.primitive d) (.normal s)]⟩ := by
  have step : ops.codec.asText (.primitive d) = some (.normal s) := by
    rw [Codec.asText,render]
    exact ite_eq_left (allowed_iff.mpr valid)
  have converted : toText ops h (.primitive d) = some (.normal s,h) := by
    change (ops.codec.asText (.primitive d)).map (fun c => (c,h)) = _
    rw [step]
    rfl
  exact run_iff.mp (normal_iff.mpr ⟨coercible,s,converted,valid,answer_iff.mp rfl,rfl⟩)

theorem symbol (m : Form) (h : Heap S) (ops : Ops S) (id : SymbolId) :
    Executes ops h (m.plan (.symbol id) [])
      ⟨.typeError,h,[.text (.symbol id) .typeError]⟩ :=
  run_iff.mp (m.error [] rfl (symbol_errors ops h id).1)

theorem primitive_independent (m : Form) (h t : Heap S) (ops other : Ops S)
    (same : ops.codec = other.codec) {d : Datum} {s : Text}
    (coercible : nullish (.primitive d) = false)
    (render : ops.codec.render d = some s) (valid : Text.Representable s) :
    (m.plan (.primitive d) []).run ops h =
      some ⟨.normal (m.answer s),h,[.text (.primitive d) (.normal s)]⟩ ∧
    (m.plan (.primitive d) []).run other t =
      some ⟨.normal (m.answer s),t,[.text (.primitive d) (.normal s)]⟩ :=
  ⟨(primitive m h ops coercible render valid).run,
    (primitive m t other coercible (by rw [← same]; exact render) valid).run⟩

end JsProof.Objects.Strings.Form
