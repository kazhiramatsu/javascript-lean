import Test262SymbolDescriptorSite

/-! The assertions before verifyProperty concern the fresh descriptor
object. They cannot invoke the getter on the unbranded prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolDescriptor
open Objects SymbolPrototype
open Values (Datum)

inductive Field where
  | setter | writable | getterType
  deriving Repr, Lean.ToExpr

structure Probe where
  field : Field
  expected : Datum
  deriving Repr, Lean.ToExpr

def Field.actual : Field → Datum
  | .setter | .writable => .undef
  | .getterType => .text (Assignments.ascii (SymbolRegistryScript.V.fn Member.description.id).typeOf)

def Probe.check (p : Probe) : Bool := Harness.same p.field.actual p.expected

def Probe.Holds (p : Probe) : Prop :=
  match p.field with
  | .setter => IntrinsicOwn.Reads result recordId IntrinsicOwn.Part.setter.key (.primitive p.expected)
  | .writable =>
    IntrinsicOwn.Present result recordId IntrinsicOwn.Part.writable.key false ∧
    ∀ call, Get call result recordId IntrinsicOwn.Part.writable.key (.object recordId) 2
      (.normal (.primitive p.expected),result)
  | .getterType =>
    IntrinsicOwn.Reads result recordId IntrinsicOwn.Part.getter.key (.object Member.description.id) ∧
    result.node Member.description.id = some Member.description.fn ∧
    p.expected = .text (Assignments.ascii "function")

theorem probe (p : Probe) (ok : p.check = true) : p.Holds := by
  obtain ⟨k,v⟩ := p
  have yes : k.actual = v := (Harness.same_iff _ _).mp ok
  cases yes
  cases k with
  | setter => exact fields.1
  | writable => exact ⟨fields.2.2,writable⟩
  | getterType => exact ⟨fields.2.1,query.2.preserves (methods .description),rfl⟩

inductive Target where
  | data (site : Site)
  | accessor (before : List Probe)
  deriving Repr, Lean.ToExpr

structure Program where
  target : Target
  value : Option Datum
  writable : Option Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr, Lean.ToExpr

def matchesValue (s : Site) : Option Datum → Bool
  | none => true
  | some v => Properties.same s.value (.primitive v)

def check (p : Program) :=
  decide (p.enumerable = false ∧ p.configurable = true) &&
    match p.target with
    | .data s => decide (p.writable = some false) && matchesValue s p.value
    | .accessor xs => decide (p.writable = none ∧ p.value = none) && xs.all Probe.check

def Tested (p : Program) : Prop :=
  match p.target with
  | .data s =>
    p.writable = some false ∧
    (∀ v, p.value = some v → s.value = .primitive v) ∧
    s.node.own s.key = some (.data s.value false p.enumerable p.configurable) ∧
    ∀ call, ∃ after, Properties.Probed call initial s.owner s.key s.value s.trial false after
  | .accessor xs =>
    p.writable = none ∧ p.value = none ∧
    IntrinsicOwn.getOwnDescriptor initial protoId objectProto Member.description.key =
      some (.normal (.object recordId),result) ∧
    BigIntMethod.Visits Probe.Holds xs ∧
    prototype.own Member.description.key = some (.accessor (some Member.description.id) none
      p.enumerable p.configurable) ∧
    ¬ Properties.Enumerates result protoId Member.description.key ∧
    ∃ after final,
      Properties.delete result protoId Member.description.key = some (.normal true,after) ∧
      after.node protoId = some final ∧ final.own Member.description.key = none

structure Verified (p : Program) : Prop where
  constructor : ∀ call, Get call initial (PrimitiveHome.address .current .symbol)
    (PrimitiveHome.key "prototype") (.object (PrimitiveHome.address .current .symbol)) 1
    (.normal (.object protoId),initial)
  function : ∀ call, Get call initial protoId Member.toPrimitive.key (.object protoId) 1
    (.normal (.object Member.toPrimitive.id),initial)
  tested : Tested p

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨SymbolPrototype.constructor,primitive_method,?_⟩
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨enumerable,configurable⟩,tests⟩ := ok
  unfold Tested
  cases which : p.target with
  | data s =>
    rw [which] at tests
    dsimp only at tests
    rw [Bool.and_eq_true,decide_eq_true_eq] at tests
    refine ⟨tests.1,?_,?_,probed s⟩
    · intro v hit
      have matched := tests.2
      rw [hit,matchesValue,Properties.same_iff] at matched
      exact matched
    · rw [enumerable,configurable];exact (data s).2
  | accessor xs =>
    rw [which] at tests
    dsimp only at tests
    rw [Bool.and_eq_true,decide_eq_true_eq] at tests
    refine ⟨tests.1.1,tests.1.2,query.1,BigIntMethod.all probe tests.2,?_,hidden,deleted⟩
    rw [enumerable,configurable];exact description_node.2

end JsProof.Test262.SymbolDescriptor
