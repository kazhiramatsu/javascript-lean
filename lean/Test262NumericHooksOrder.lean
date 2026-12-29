import Test262NumericPrefix
import Test262ArrayPrimitiveConversion
import Test262BoxedRealm
import Test262NumericBindingRead

/-!
Order and abrupt completion for arbitrary closed user method bodies.
The shared ArrayPrimitive realm supplies inherited methods, fresh
object-valued returns and exact receiver checks. A method is invoked a
second time only when a second source expression calls the global.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericHooks
open JsProof.Values JsProof.Objects
open ArrayPrimitive (Body Methods Call Memory EventLog objectId initial conversion)
open NumericPrefix (V Invoked)

def valueCall (m : Methods) := if m.value.isSome then Call.number else .inheritedNumber
def textCall (m : Methods) := if m.string.isSome then Call.string else .inheritedString

-- Only a normal object-valued first answer can trigger the second
-- candidate. Inherited valueOf returns the original object.
def order (m : Methods) : Conversion.Hint → EventLog
  | .string =>
    match m.string with
    | some .object => [.string,valueCall m]
    | _ => [textCall m]
  | .number =>
    match m.value with
    | some .object | none => [valueCall m,textCall m]
    | _ => [.number]

def operations (m : Methods) := (ArrayPrimitive.ops m).numbers

def effects (m : Methods) (hint : Conversion.Hint) : Option EventLog :=
  (Conversion.Exotic.run (conversion m) Symbols.Constant.toPrimitive.id (initial m)
    (some hint) (.object objectId)).map fun o => o.2.extra

-- No bounds on the numeric payloads or thrown UTF-16 units.
theorem dispatch (m : Methods) (hint : Conversion.Hint) : effects m hint = some (order m hint) := by
  obtain ⟨v,s⟩ := m
  cases v with
  | none =>
    cases s with
    | none => cases hint <;> rfl
    | some b => cases b <;> cases hint <;> rfl
  | some a =>
    cases s with
    | none => cases a <;> cases hint <;> rfl
    | some b => cases a <;> cases b <;> cases hint <;> rfl

theorem conversion_trace {m : Methods}
    (run : ArrayPrimitive.selected m hint out) :
    Conversion.Ordinary (conversion m) (initial m) objectId hint out ∧
      out.2.extra = order m hint := by
  have logged := dispatch m hint
  unfold effects at logged
  rw [Conversion.Exotic.run_iff.mpr run] at logged
  exact ⟨(ArrayPrimitive.no_exotic _ _ _).mp run,Option.some.inj logged⟩

theorem recorded {A : Type} {step : V → Option (Objects.Completion A)}
    {m : Methods} {out : Outcome EventLog A}
    (run : Strings.Coerced (operations m) (initial m) (.object objectId) hint step out) :
    out.2.extra = order m hint := by
  cases run with
  | typeError ok | thrown ok | value ok _ =>
    have trace := conversion_trace (m := m) (hint := hint) ok
    exact trace.2

inductive Use where
  | floating | integer | radix
  deriving Repr,DecidableEq,Lean.ToExpr

def Use.op : Use → NumericPrefix.Op
  | .floating => .floating
  | _ => .integer

def Use.input : Use → V
  | .radix => .primitive (.text [49,49])
  | _ => .object objectId

def Use.base : Use → V
  | .radix => .object objectId
  | _ => .undef

def Use.hint : Use → Conversion.Hint
  | .radix => .number
  | _ => .string

abbrev Entered (m : Methods) (k : Use) (p : NumericPrefix.Policy) :=
  Invoked (operations m) p k.op (initial m) k.input k.base

theorem from_text (run : Invoked (operations m) p op (initial m) (.object objectId) .undef out) :
    out.2.extra = order m .string := by
  cases run with
  | denied hit | threw hit =>
    have trace := recorded (m := m) (hint := .string) hit
    exact trace
  | resume hit more =>
    have trace := recorded (m := m) (hint := .string) hit
    cases more with
    | floating => exact trace
    | integer co _ | denied co | threw co =>
      cases co <;> rename_i first <;> try cases first
      all_goals first | exact trace | (rename_i a _;cases a;exact trace)

theorem from_radix (run : Entered m .radix p out) : out.2.extra = order m .number := by
  cases run with
  | denied hit | threw hit =>
    have bad := Strings.coerce_iff.mpr hit
    cases bad
  | resume hit more =>
    have ok := Strings.coerce_iff.mpr hit
    cases ok
    cases more with
    | integer rad _ | denied rad | threw rad =>
      have trace := recorded (m := m) (hint := .number) rad
      exact trace

theorem order_exact (run : Entered m k p out) : out.2.extra = order m k.hint := by
  cases k with
  | floating | integer => exact from_text run
  | radix => exact from_radix run

end JsProof.Test262.NumericHooks
