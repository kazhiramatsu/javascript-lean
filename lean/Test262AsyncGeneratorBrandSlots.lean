import Test262AsyncGeneratorBrandRealm

/-!
ECMA-262 (2025) §27.6.3.3. A primitive has no object slots. The generator context, state and queue are checked before comparing the brand. Empty is represented by none. The empty String is distinct. A synchronous generator's slots are separate even when its brand is also empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Values (Text)

inductive Phase where
  | start | yielded | executing | draining | completed
  deriving Repr

structure Slots where
  context : Bool := false
  state : Option Phase := none
  queue : Bool := false
  brand : Option Text := none
  sync : Bool := false
  deriving Repr

abbrev Layout := Option Slots

def Receiver.layout : Receiver → Layout
  | .scalar _ | .symbol => none
  | .syncIterator => some {sync := true}
  | .plain | .function | .factory | .prototype => some {}

def validate (brand : Option Text) : Layout → Objects.Completion Unit
  | none => .typeError
  | some slots =>
    if !slots.context then .typeError
    else if slots.state.isNone then .typeError
    else if !slots.queue then .typeError
    else if slots.brand = brand then .normal ()
    else .typeError

theorem valid_iff (slots : Slots) (brand : Option Text) :
    validate brand (some slots) = .normal () ↔
      slots.context = true ∧ slots.state.isSome = true ∧ slots.queue = true ∧
      slots.brand = brand := by
  obtain ⟨context,state,queue,x,sync⟩ := slots
  cases context with
  | false => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | true =>
    cases state with
    | none => exact ⟨fun h => (by cases h),fun h => by cases h.2.1⟩
    | some phase =>
      cases queue with
      | false => exact ⟨fun h => (by cases h),fun h => by cases h.2.2.1⟩
      | true =>
        change (if x = brand then Objects.Completion.normal () else .typeError) = .normal () ↔ _
        by_cases eq : x = brand
        · rw [ite_eq_left eq]
          exact ⟨fun _ => ⟨rfl,rfl,rfl,eq⟩,fun _ => rfl⟩
        · rw [ite_eq_right eq]
          exact ⟨fun h => (by cases h),fun h => False.elim (eq h.2.2.2)⟩

theorem incompatible (v : Receiver) : validate none v.layout = .typeError := by
  cases v <;> rfl

theorem inherited_without_slots :
    Objects.Lineage.contains realm 8 2 = some true ∧
      validate none Receiver.prototype.layout = .typeError :=
  ⟨shared_prototype.2.2,incompatible _⟩

theorem empty_brand (phase : Phase) :
    validate none (some {context := true,state := some phase,queue := true}) = .normal () ∧
    validate none (some {context := true,state := some phase,queue := true,brand := some []}) =
      .typeError := ⟨rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorBrand
