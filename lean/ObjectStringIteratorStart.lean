import ObjectStringIterator
import ObjectStringExpression

/-! ECMA-262 (2025) §22.1.3.36. String iteration starts only after
RequireObjectCoercible and ToString. Conversion may run user code,
including code that throws after mutating the heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Iteration
open Values (Text)
variable {S : Type} {ops : Ops S} {h : Heap S} {v : Value} {out : Outcome S Cursor}

def create (ops : Ops S) (h : Heap S) (v : Value) : Option (Outcome S Cursor) :=
  if nullish v then some (.typeError,h)
  else (toText ops h v).map (Outcome.map Cursor.ready)

inductive Creates (ops : Ops S) (h : Heap S) (v : Value) : Outcome S Cursor → Prop where
  | nullish : Strings.nullish v = true → Creates ops h v (.typeError,h)
  | coerced : Strings.nullish v = false →
      Coerced ops h v .string ops.codec.asText result →
      Creates ops h v (Outcome.map Cursor.ready result)

theorem creates_iff : create ops h v = some out ↔ Creates ops h v out := by
  constructor
  · unfold create
    split
    next yes => intro ok;cases ok;exact .nullish yes
    next no =>
      intro ok
      obtain ⟨_,first,rfl⟩ := Assign.map_some ok
      exact .coerced (Bool.eq_false_iff.mpr no) (coerce_iff.mp first)
  · intro step
    cases step with
    | nullish yes => rw [create,ite_eq_left yes]
    | coerced ok converted =>
      unfold create toText
      rw [ok,ite_eq_right (by decide),coerce_iff.mpr converted];rfl

theorem Creates.unique (a : Creates ops h v out) (b : Creates ops h v other) : out = other :=
  Option.some.inj ((creates_iff.mpr a).symm.trans (creates_iff.mpr b))

theorem string_input (valid : Text.Representable s) (ops : Ops S) (h : Heap S) :
    Creates ops h (Composition.text s) (.normal (.ready s),h) :=
  .coerced (result := (.normal s,h)) rfl (coerce_iff.mp (Composition.as_text valid ops h))

theorem thrown (ok : nullish v = false)
    (failed : Conversion.Exotic.Converts ops.conversion ops.toPrimitive h
      (some .string) v (.throwValue e,t)) :
    Creates ops h v (.throwValue e,t) :=
  .coerced (result := (.throwValue e,t)) ok (.thrown failed)

end JsProof.Objects.Strings.Iteration
