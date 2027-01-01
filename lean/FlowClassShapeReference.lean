import FlowClassShapeCalls
import FlowClassOrdinarySet

/-! Evaluate the receiver before converting the property name, with
    the constructor from the selected scope. Distinguish a prototype
    access from construction. Assignment must reach a real setter. -/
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
open Objects.ClassDefinition (Parent Heritage method)
open Objects.ClassDefinition (Field Pending Captured Filled Interrupted)
open Flow.Linear.Commands (receipt)
open Flow.Linear (isolate isolate_eq Cell)

def receiver (s : Scope) : Receiver → Instruction ObjectId
  | .ctor => .done s.layout.ctor
  | .proto =>
    (read s s.layout.ctor (key "prototype")).bind fun v =>
    insist (decide (v = .object s.layout.prototype)) (.done s.layout.prototype)
  | .fresh =>
    insist (!s.declaration.derived)
      (ClassDefault.DefaultFlow.constructBase .empty [] s.layout.ctor)

theorem receiver_effect (s r h) : effect (receiver s r) h = s.receiver h r := by
  cases r with
  | ctor => rfl
  | proto =>
    rw [receiver,sequence,read_effect,Scope.receiver]
    cases s.read h s.layout.ctor (key "prototype") with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = .object s.layout.prototype) <;> rfl
  | fresh =>
    rw [receiver,Flow.Linear.test,Scope.receiver]
    cases s.declaration.derived with
    | false => exact ClassDefault.DefaultFlow.base_effect ..
    | true => rfl

def reference (s : Scope) (site : Site) : Instruction (ObjectId × Key) :=
  .read fun h =>
  insist (s.owns h site.owner) <|
  (receiver s site.base).bind fun id =>
  (resolve site.name).bind fun k => .done (id,k)

theorem reference_effect (s site h) :
    effect (reference s site) h =
      (s.reference h site).map fun r => ((r.1,r.2.1),r.2.2) := by
  rw [reference,effect,Flow.Linear.test,Scope.reference]
  cases s.owns h site.owner with
  | false => rfl
  | true =>
    dsimp only [guard,Option.pure_def,Option.bind_eq_bind]
    rw [ite_eq_left (Eq.refl true)]
    dsimp only [Option.bind_some]
    rw [sequence,receiver_effect]
    cases s.receiver h site.base with
    | none => rfl
    | some pair =>
      rcases pair with ⟨id,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,resolve_effect]
      cases site.name.resolve u <;> rfl

def setter (s : Scope) (id : ObjectId) (k : Key) (v : V) : Instruction Unit :=
  .read fun h =>
  (Flow.OrdinaryAccess.lookup id k h.nodes.length).bind fun
    | some ⟨_,.accessor _ (some fn) _ _⟩ =>
      (invokeBody s fn (.object id) [v]).bind fun
        | .normal _ => .done ()
        | _ => .blocked "abrupt setter"
    | _ => .blocked "missing setter"

theorem setter_effect (s id k v h) :
    effect (setter s id k v) h = (s.applySetter h id k v).map receipt := by
  rw [setter,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.lookup_iff ..),
    Scope.applySetter]
  cases search h id k h.nodes.length with
  | none => rfl
  | some hit =>
    cases hit with
    | none => rfl
    | some found =>
      rcases found with ⟨owner,d⟩
      cases d with
      | data => rfl
      | accessor g fn e c =>
        cases fn with
        | none => rfl
        | some f =>
          dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
          rw [sequence,invoke_effect]
          cases s.calls f (.object id) [v] h with
          | mk result t => cases result <;> rfl

theorem writes {s id k v h t} (ran : Flow.Runs machine (setter s id k v) h () t) :
    Flow.Runs machine (Flow.OrdinaryAccess.set (invokeBody s) id k v (.object id) h.nodes.length)
      h (.normal true) t := by
  have witness := setter_iff.mp ((Flow.Linear.Commands.exact_run (setter_effect ..)).mp ran)
  exact (Flow.OrdinaryAccess.set_iff (calls s) ..).mpr (Objects.set_iff.mp witness.set)

end JsProof.Test262.ClassShape.ShapeFlow
