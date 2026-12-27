import Test262RegexpFlagPropertyRead

/-! Borrowed calls use the accessor identity from a descriptor snapshot.
Argument evaluation in this fragment exposes only the primitive or
object brand. No ToObject is applied by Function.prototype.call.
A fresh ordinary object, array, function and arguments object all lack
the RegExp slot. Any identity with that property is covered. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagAccess
open Objects
open Values (Datum)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open StringFlags (prototype origin reading)

inductive Other where
  | plain | array | arguments | closure
  deriving Repr, Lean.ToExpr

inductive Receiver where
  | primitive (d : Datum)
  | symbol
  | prototype
  | other (kind : Other)
  deriving Repr, Lean.ToExpr

def Receiver.Denotes (slot : RegExpFlags.Slots) : Receiver → Objects.Value → Prop
  | .primitive d,v => v = .primitive d
  | .symbol,v => ∃ i, v = .symbol i
  | .prototype,v => v = .object StringFlags.prototype ∧ slot StringFlags.prototype = none
  | .other _,v => ∃ i, v = .object i ∧ i ≠ StringFlags.prototype ∧ slot i = none

theorem realized (x : Receiver) :
    ∃ v, x.Denotes (fun _ => none) v := by
  cases x with
  | primitive d => exact ⟨.primitive d,rfl⟩
  | symbol => exact ⟨.symbol 0,0,rfl⟩
  | prototype => exact ⟨.object prototype,rfl,rfl⟩
  | other _ => exact ⟨.object 36,36,rfl,by decide,rfl⟩

def Receiver.answer : Receiver → Objects.Completion Objects.Value
  | .prototype => .normal .undef
  | _ => .typeError

theorem classification {x : Receiver} (denotes : x.Denotes slot v) (f : Flag) :
    RegExpFlags.has prototype slot f v = x.answer := by
  cases x with
  | primitive _ => cases denotes; rfl
  | symbol => obtain ⟨i,rfl⟩ := denotes; rfl
  | prototype =>
    obtain ⟨rfl,missing⟩ := denotes
    exact RegExpFlags.has_prototype missing
  | other _ =>
    obtain ⟨_,rfl,ne,missing⟩ := denotes
    exact RegExpFlags.has_other missing ne

def Extracted (f : Flag) :=
  let s := Site.flag f
  IntrinsicOwn.getOwnDescriptor s.initial prototype 0 f.key =
    some (.normal (.object s.recordId),s.result) ∧
  IntrinsicOwn.Reads s.result s.recordId IntrinsicOwn.Part.getter.key (.object (reading f)) ∧
  s.result.node (reading f) = some s.function ∧
  StringFlags.callable StringFlags.initial.heap (.object (reading f)) = true

theorem extracted (f : Flag) : Extracted f := by
  have key : (Site.flag f).key = f.key := by cases f <;> rfl
  exact ⟨key ▸ (RegexpFlagProperty.query (.flag f)).1,
    RegexpFlagProperty.getter (.flag f),RegexpFlagProperty.function (.flag f),
    by cases f <;> rfl⟩

def Forwarded (f : Flag) (x : Receiver) (result : Objects.Completion Objects.Value) :=
  ∀ scope v, x.Denotes (StringFlags.original scope) v →
    ∀ h, StringFlags.getter scope (reading f) v [] h = (result,h)

theorem forwarded (f : Flag) (x : Receiver) : Forwarded f x x.answer := by
  intro scope v represents h
  rw [StringFlags.getter,StringFlags.found]
  exact congrArg (fun c => (c,h)) (classification represents f)

end JsProof.Test262.RegexpFlagAccess
