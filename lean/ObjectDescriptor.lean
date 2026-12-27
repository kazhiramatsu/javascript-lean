import ObjectModel

/-! Partial property descriptors and ordinary updates, ECMA-262 (2025)
§§6.2.6 and 10.1.6. A missing accessor field is distinct from an explicit
undefined. Present callable fields carry object identities. Conversion
from a JavaScript object checks callability before reaching this layer.
Values have a canonical NaN and two zeros, so equality tests SameValue. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Properties

structure Fields where
  enumerable : Option Bool := none
  configurable : Option Bool := none
  value : Option Value := none
  writable : Option Bool := none
  getter : Option (Option ObjectId) := none
  setter : Option (Option ObjectId) := none
  deriving Repr, DecidableEq, Lean.ToExpr

def Fields.data (d : Fields) : Bool := d.value.isSome || d.writable.isSome

def Fields.accessor (d : Fields) : Bool := d.getter.isSome || d.setter.isSome

def Fields.valid (d : Fields) : Bool := !(d.data && d.accessor)

def Fields.full : Descriptor → Fields
  | .data x w e c =>
    { value := some x, writable := some w,
      enumerable := some e, configurable := some c }
  | .accessor g s e c =>
    { getter := some g, setter := some s,
      enumerable := some e, configurable := some c }

def Fields.complete (d : Fields) : Descriptor :=
  let e := d.enumerable.getD false
  let c := d.configurable.getD false
  if d.accessor then .accessor (d.getter.getD none) (d.setter.getD none) e c
  else .data (d.value.getD .undef) (d.writable.getD false) e c

-- On a kind change only the common attributes survive. Omitting both
-- families of fields preserves the current kind.
def Fields.merge (d : Fields) (old : Descriptor) : Descriptor :=
  let e := d.enumerable.getD old.enumerable
  let c := d.configurable.getD old.configurable
  match old with
  | .data x w .. =>
    if d.accessor then .accessor (d.getter.getD none) (d.setter.getD none) e c
    else .data (d.value.getD x) (d.writable.getD w) e c
  | .accessor g s .. =>
    if d.data then .data (d.value.getD .undef) (d.writable.getD false) e c
    else .accessor (d.getter.getD g) (d.setter.getD s) e c

theorem full_valid (desc : Descriptor) : (Fields.full desc).valid = true := by
  cases desc <;> rfl

theorem full_complete (desc : Descriptor) : (Fields.full desc).complete = desc := by
  cases desc <;> rfl

theorem full_merge (old desc : Descriptor) : (Fields.full desc).merge old = desc := by
  cases old <;> cases desc <;> rfl

theorem empty_merge (desc : Descriptor) : ({} : Fields).merge desc = desc := by
  cases desc <;> rfl

theorem merge_flags (d : Fields) (old : Descriptor) :
    (d.merge old).enumerable = d.enumerable.getD old.enumerable ∧
    (d.merge old).configurable = d.configurable.getD old.configurable := by
  cases old with
  | data =>
    cases h : d.accessor <;> simp only [Fields.merge,h] <;> exact ⟨rfl,rfl⟩
  | accessor =>
    cases h : d.data <;> simp only [Fields.merge,h] <;> exact ⟨rfl,rfl⟩

def compatible (old next : Descriptor) : Bool :=
  old.configurable || (!next.configurable && decide (old.enumerable = next.enumerable) &&
    match old, next with
    | .data x w .., .data y w' .. => w || (!w' && decide (x = y))
    | .accessor g s .., .accessor g' s' .. => decide (g = g') && decide (s = s')
    | _, _ => false)

-- Specification in terms of the guarantees made by an existing property.
def Permitted (old next : Descriptor) : Prop :=
  old.configurable = true ∨
  (next.configurable = false ∧ old.enumerable = next.enumerable) ∧
    match old, next with
    | .data x w .., .data y w' .. => w = true ∨ w' = false ∧ x = y
    | .accessor g s .., .accessor g' s' .. => g = g' ∧ s = s'
    | _, _ => False

theorem compatible_iff (old next : Descriptor) :
    compatible old next = true ↔ Permitted old next := by
  cases old <;> cases next <;>
    simp only [compatible, Permitted, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Bool.false_eq_true]

-- none denotes a rejected change. A caller checks validity separately
-- when ToPropertyDescriptor must throw before consulting the target.
def validate (extensible : Bool) (current : Option Descriptor) (d : Fields) :
    Option Descriptor :=
  if d.valid then
    match current with
    | none => if extensible then some d.complete else none
    | some old =>
      let next := d.merge old
      if compatible old next then some next else none
  else none

def Allowed (extensible : Bool) (current : Option Descriptor) (d : Fields)
    (next : Descriptor) : Prop :=
  d.valid = true ∧ match current with
    | none => extensible = true ∧ d.complete = next
    | some old => Permitted old (d.merge old) ∧ d.merge old = next

theorem validate_iff {extensible : Bool} {current : Option Descriptor} {d : Fields}
    {next : Descriptor} :
    validate extensible current d = some next ↔ Allowed extensible current d next := by
  unfold validate Allowed
  cases current with
  | none => cases vd : d.valid <;> cases extensible <;> simp
  | some old =>
    simp only [← compatible_iff]
    cases vd : d.valid <;> cases ok : compatible old (d.merge old) <;> simp

theorem frozen_data {x : Value} {e : Bool} {next : Descriptor}
    (allowed : Permitted (.data x false e false) next) :
    next = .data x false e false := by
  cases next with
  | accessor =>
    rcases allowed with bad | ⟨_,bad⟩ <;> cases bad
  | data y w' e' c' =>
    change false = true ∨ (c' = false ∧ e = e') ∧ (false = true ∨ w' = false ∧ x = y) at allowed
    rcases allowed with bad | ⟨⟨rfl,rfl⟩,bad | ⟨rfl,rfl⟩⟩
    · cases bad
    · cases bad
    · rfl

theorem fixed_accessor {g s : Option ObjectId} {e : Bool} {next : Descriptor}
    (allowed : Permitted (.accessor g s e false) next) :
    next = .accessor g s e false := by
  cases next with
  | data =>
    rcases allowed with bad | ⟨_,bad⟩ <;> cases bad
  | accessor g' s' e' c' =>
    change false = true ∨ (c' = false ∧ e = e') ∧ g = g' ∧ s = s' at allowed
    rcases allowed with bad | ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    · cases bad
    · rfl

end JsProof.Objects.Properties
