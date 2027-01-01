import FlowClassShapeSnapshot
import FlowClassErrorCatch
import FlowClassBoxLiteral

/-! Restricted properties require the actual inherited descriptor.
    Reuse the descriptor found by the search and invoke its getter
    or setter on the inspected function. The catch allocates only
    after an implicit TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassShape.ShapeFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow renaming Code → Instruction
open SuperMethod.MethodFlow (Answer Dispatcher)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Classes.Restricted (RestrictedKey)
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)

def restricted (s : Scope) : Dispatcher := fun id self args =>
  if id = poison then .done .typeError else invokeBody s id self args

theorem restricted_iff (s) :
    Flow.OrdinaryAccess.Dispatches machine (restricted s) s.restrictedCalls := by
  intro id self args h out t
  rw [Flow.Linear.runs_iff]
  dsimp only [restricted,Scope.restrictedCalls]
  by_cases same : id = poison
  · rw [ite_eq_left same,ite_eq_left same]; rfl
  · rw [ite_eq_right same,ite_eq_right same,invoke_effect]

def raiseOnAccess (s : Scope) (fn : ObjectId) (k : RestrictedKey) (write : Bool)
    (v : V) (d : Option Descriptor) : Instruction Unit :=
  if write then
    (Flow.OrdinaryAccess.write (restricted s) (key k.text) v (.object fn) d).bind fun
      | .typeError => .done ()
      | _ => .blocked "restricted setter did not raise TypeError"
  else
    (Flow.OrdinaryAccess.read (restricted s) (.object fn) d).bind fun
      | .typeError => .done ()
      | _ => .blocked "restricted getter did not raise TypeError"

theorem raises (s fn k write v h) :
    effect (raiseOnAccess s fn k write v (some forbiddenDescriptor)) h = some (receipt h) := by
  have blocked (args : List V) : restricted s poison (.object fn) args = .done .typeError := by
    rw [restricted,ite_eq_left (Eq.refl poison)]
  cases write with
  | false =>
    rw [raiseOnAccess,ite_eq_right (by decide : false ≠ true),
      forbiddenDescriptor,Flow.OrdinaryAccess.read,blocked]
    rfl
  | true =>
    rw [raiseOnAccess,ite_eq_left (Eq.refl true),forbiddenDescriptor,
      Flow.OrdinaryAccess.write,blocked]
    rfl

def inherited (s : Scope) (fn : ObjectId) (k : RestrictedKey) (write : Bool) (v : V) :
    Instruction Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup fn (key k.text) h.nodes.length).bind fun hit =>
  insist (decide (hit = some ⟨functionProto,forbiddenDescriptor⟩))
    (raiseOnAccess s fn k write v (hit.map Found.descriptor))

theorem inherited_iff {s fn k write v h t} :
    Flow.Runs machine (inherited s fn k write v) h () t ↔
      Inherited h fn k ∧ Throws s h fn k write v ∧ h = t := by
  rw [inherited,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨hit,u,ran,checked⟩
    obtain ⟨read,rfl⟩ := Flow.OrdinaryAccess.unchanged.mp ran
    by_cases found : hit = some ⟨functionProto,forbiddenDescriptor⟩
    · cases found
      rw [decide_eq_true (Eq.refl _)] at checked
      have actual := search_iff.mpr read
      have eq : effect (raiseOnAccess s fn k write v (some forbiddenDescriptor)) h =
          some ((),t) := Flow.Linear.runs_iff.mp checked
      rw [raises] at eq
      cases eq
      exact ⟨actual,inherited_throws s actual write v,rfl⟩
    · rw [decide_eq_false found] at checked
      cases checked
  · rintro ⟨hit,_,rfl⟩
    refine ⟨_,_,Flow.OrdinaryAccess.unchanged.mpr ⟨search_iff.mp hit,rfl⟩,?_⟩
    rw [decide_eq_true (Eq.refl _)]
    exact Flow.Linear.runs_iff.mpr (raises ..)

end JsProof.Test262.ClassShape.ShapeFlow
