import ObjectStringDispatchInvalid
import Test262StringNonCallableSetup

/-! Stop at the TypeError produced by GetMethod when the value
returned by an accessor is present and non-callable. This proof
is uniform over the getter's captured value, including symbols. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringNonCallable
open Objects
open StringScripts (State World)
open StringFlags (tick)

def getter (x : Frame) (v : Objects.Value) : Calls State := fun id this args h =>
  if active x.installed.scope id then (.normal v,tick h)
  else StringFlags.getter x.installed.scope id this args h

def ops (b : Body) (x : Frame) (v : Objects.Value) : Strings.Protocol.Ops State :=
  let scope := x.installed.scope
  let inherited := StringFlags.ops scope
  {inherited with strings.conversion.get := fun h i k =>
    if k = b.key then get (getter x v) h i k (.object i) 3
    else StringFlags.read scope h i k}

theorem distinct (b : Body) : Strings.Protocol.flags ≠ b.key := by
  intro clash
  cases clash

theorem separate (b : Body) (global : b.method.global = true) :
    StringScripts.matchKey ≠ b.key := by
  cases b with
  | mk _ m _ _ =>
    cases m <;> cases global <;> intro same <;> cases same

theorem lookup (ready : Prepared b x) (v : Objects.Value) :
    Get (getter x v) x.ready x.id b.key (.object x.id) 3 (.normal v,tick x.ready) := by
  obtain ⟨_,node,own⟩ := ready.property
  refine ⟨_,.own node own,?_⟩
  apply read_iff.mpr
  change getter x v x.fn (.object x.id) [] x.ready = _
  rw [getter,ready.callback]
  rfl

theorem method (ready : Prepared b x) (v : Objects.Value) :
    Strings.Protocol.getV (ops b x v) x.ready (b.input x.id) =
      some (.normal v,tick x.ready) := by
  change (if b.key = b.key then _ else _) = _
  rw [ite_eq_left rfl]
  exact get_iff.mp (lookup ready v)

theorem rendered (ready : Prepared b x) (v : Objects.Value) :
    Strings.toText (ops b x v).strings x.ready (.primitive (.text x.flags)) =
      some (.normal x.flags,x.ready) := by
  have good : StringScripts.codec.asText (.primitive (.text x.flags)) =
      some (.normal x.flags) := by
    change (if Strings.allowed x.flags then some (Objects.Completion.normal x.flags) else none) = _
    rw [ite_eq_left ready.string]
  exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl) good)

theorem invalid (ready : Prepared b x) (global : b.method.global = true)
    (present : Strings.nullish v = false)
    (bad : StringFlags.callable (tick x.ready) v = false) (ed : Strings.Protocol.Edition) :
    Strings.Protocol.Executed ed (ops b x v) (b.input x.id) x.installed.heap
      (.typeError,tick x.ready) := by
  have read : (ops b x v).strings.conversion.get x.tested x.id Strings.Protocol.flags =
      some (.normal (.primitive (.text x.flags)),x.ready) := by
    change (if Strings.Protocol.flags = b.key then
      get (getter x v) x.tested x.id Strings.Protocol.flags (.object x.id) 3
      else StringFlags.read x.installed.scope x.tested x.id Strings.Protocol.flags) = _
    rw [ite_eq_right (distinct b)]
    exact ready.flags
  exact Strings.Protocol.invalid_after_flags rfl rfl global ready.pattern read
    (rendered ready v) ready.global (method ready v) present bad ed

end JsProof.Test262.StringNonCallable
