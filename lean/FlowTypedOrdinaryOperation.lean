import FlowClassOrdinarySet
import FlowClassLinearFallback
import FlowLinearOptional
import Test262TypedArrayOrdinaryKeys

/-! Route ordinary keys through concrete prototype lookup, accessor call,
and receiver update. Preserve the accessor's argument list on throws. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayOrdinaryComposition
open TypedArrayOrdinary
open Flow.Linear (Code machine effect sequence fetch continue_eq lookup_eq)
open Objects (Key ObjectId)
open Values (Text)

def fire : Flow.OrdinaryAccess.Dispatcher TypedArrayOrdinary.State Empty Empty :=
  fun id self args => .read fun h =>
    let answer := match h.extra.handlers.find? (fun pair => pair.1 == id) with
      | some (_,.literal d) => Objects.Completion.normal (Objects.Value.primitive d)
      | some (_,.raises) => failure
      | none => .typeError
    .write {h with extra := {h.extra with trace := h.extra.trace ++ [⟨id,self,args⟩]}}
      (.done answer)

theorem fire_iff : Flow.OrdinaryAccess.Dispatches machine fire call := by
  intro id self args h answer t
  rw [Flow.Linear.runs_iff]
  rfl

def operation (id : ObjectId) (key : Key) : Operation →
    Code Store (Objects.Completion Objects.Value)
  | .get => Flow.OrdinaryAccess.get fire id key (.object id) 4
  | .put v => (Flow.OrdinaryAccess.set fire id key (.primitive v) (.object id) 4).bind
    fun result => .done (result.map flag)
  | .has => (Flow.OrdinaryAccess.lookup id key 4).bind fun hit => .done (.normal (flag hit.isSome))
  | .own field => .read fun h => fetch (h.node id) fun o =>
    fetch (TypedArrayIndex.observed field (o.own key)) fun v => .done (.normal v)
  | .define d => .read fun h =>
    let (fields,prepared) := prepare h d
    .write prepared (.read fun s =>
      fetch (s.node id) fun o => fetch (Objects.Properties.define o key fields) fun updated =>
        .write (s.setNode id updated) (.done (.normal .undef)))
  | .erase => .read fun h => fetch (h.node id) fun o =>
    if (o.own key).all Objects.Descriptor.configurable then
      .write (h.setNode id (o.erase key)) (.done (.normal (flag true)))
    else .blocked "nonconfigurable ordinary property"

theorem operation_eq (id : ObjectId) (key : Key) (op : Operation) (h : Store) :
    effect (operation id key op) h = applyOp h id key op := by
  cases op with
  | get =>
    exact Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff fire_iff _ _ _ _) h
  | put v =>
    rw [operation,sequence,Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.set_iff fire_iff _ _ _ _ _),applyOp]
    apply continue_eq
    rintro ⟨v,u⟩; rfl
  | has =>
    rw [operation,sequence,Flow.Linear.effect_of_implements
      (Flow.OrdinaryAccess.lookup_iff _ _ _),applyOp]
    cases Objects.search h id key 4 <;> rfl
  | own field =>
    rw [operation,effect,applyOp]
    apply lookup_eq; intro
    apply lookup_eq; intro; rfl
  | define d =>
    rw [operation,effect,effect,effect,applyOp]
    apply lookup_eq; intro
    apply lookup_eq; intro; rfl
  | erase =>
    rw [operation,effect,applyOp]
    apply lookup_eq; intro o
    cases (o.own key).all Objects.Descriptor.configurable <;> rfl

end JsProof.Test262.TypedArrayOrdinaryComposition
