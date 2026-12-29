import Test262UriLiteral
import Test262NumericHooks

/-!
ECMA-262 2025 §§7.1.1, 7.1.17, 19.2.6. Conversion uses the string hint, real inherited tags, typed exception completions and a fresh allocation per invoked object-valued callback. Function bodies are closed over their return or throw literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHooks
open JsProof.Values JsProof.Objects
open UriBinding (Native)
open ArrayPrimitive (Call Memory EventLog objectId Answer valueFn stringFn record)
open GeneratorMeta (V)

inductive Body where
  | text (s : Text)
  | object
  | fail (s : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Methods where
  value : Option Body
  string : Option Body
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Only the slot layout and object-versus-primitive distinction are
projected. The call dispatch below evaluates the original text body. -/
def Body.slot : Body → ArrayPrimitive.Body
  | .text _ => .nat 0
  | .object => .object
  | .fail s => .fail s

def Methods.slots (m : Methods) : ArrayPrimitive.Methods :=
  ⟨m.value.map Body.slot,m.string.map Body.slot⟩

def initial (m : Methods) := ArrayPrimitive.initial m.slots

def Body.reply (h : Memory) : Body → Answer
  | .text s => (.normal (.primitive (.text s)),h)
  | .object => ArrayPrimitive.Body.reply h .object
  | .fail s => (.throwValue (.primitive (.text s)),h)

def dispatch (m : Methods) (h : Memory) (fn : V) : Option Answer :=
  if fn = .object valueFn then m.value.map (Body.reply (record .number h))
  else if fn = .object stringFn then m.string.map (Body.reply (record .string h))
  else ArrayPrimitive.dispatch m.slots h fn

def conversion (m : Methods) : Conversion.Operations EventLog :=
  { ArrayPrimitive.conversion m.slots with
    call := fun h fn self args =>
      if self = .object objectId ∧ args = [] then dispatch m h fn else none }

def operations (m : Methods) : Strings.Ops EventLog :=
  { NumericHooks.operations m.slots with conversion := conversion m }

theorem receiver (hit : (conversion m).call h fn self args = some out) :
    self = .object objectId ∧ args = [] := by
  change (if self = .object objectId ∧ args = [] then dispatch m h fn else none) = _ at hit
  split at hit
  · assumption
  · cases hit

theorem fresh (h : Memory) :
    ∃ i t, Body.reply h .object = (.normal (.object i),t) ∧
      h.node i = none ∧ t.node i = some ArrayPrimitive.empty ∧
      (∀ j o, h.node j = some o → t.node j = some o) := ArrayPrimitive.object_fresh h

theorem inherited (hit : (conversion m).call h (.object ArrayPrimitive.inheritedString)
      (.object objectId) [] = some out) :
    Tagging.Describes ArrayPrimitive.tags (record .inheritedString h) (.object objectId) out :=
  ArrayPrimitive.inherited_tag (m:=m.slots) hit

def order (m : Methods) := NumericHooks.order m.slots .string

def allocated (m : Methods) : Nat :=
  match m.string with
  | some .object => if m.value = some .object then 2 else 1
  | _ => 0

def trace (m : Methods) :=
  (Conversion.Exotic.run (conversion m) Symbols.Constant.toPrimitive.id (initial m)
    (some .string) (.object objectId)).map fun o => (o.2.extra,o.2.nodes.length)

theorem exact_trace (m : Methods) :
    trace m = some (order m,(initial m).nodes.length + allocated m) := by
  obtain ⟨v,s⟩ := m
  cases v with
  | none =>
    cases s with
    | none => rfl
    | some b => cases b <;> rfl
  | some a =>
    cases s with
    | none => cases a <;> rfl
    | some b => cases a <;> cases b <;> rfl

def Converts (m : Methods) :=
  Strings.Coerced (operations m) (initial m) (.object objectId) .string
    (operations m).codec.asText

theorem Converts.effects {out : Outcome EventLog Text} (ok : Converts m out) :
    out.2.extra = order m ∧ out.2.nodes.length = (initial m).nodes.length + allocated m := by
  have found := exact_trace m
  unfold trace at found
  cases ok with
  | typeError run | thrown run | value run _ =>
    rw [show Conversion.Exotic.run (conversion m) Symbols.Constant.toPrimitive.id (initial m)
        (some .string) (.object objectId) = some _ from Conversion.Exotic.run_iff.mpr run] at found
    exact Prod.mk.inj (Option.some.inj found)

theorem throws_first (v : Option Body) (e : Text) :
    let m : Methods := ⟨v,some (.fail e)⟩
    Strings.toText (operations m) (initial m) (.object objectId) =
      some (.throwValue (.primitive (.text e)),record .string (initial m)) := by
  cases v <;> rfl

end JsProof.Test262.UriHooks
