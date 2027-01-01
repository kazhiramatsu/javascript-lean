import FlowClassShapeBlock

/-! Read a binding in the enclosing environment, or find a
    constructor, instance or prototype reference. A successful
    assertion leaves all getter, setter and allocation effects live. -/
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
open Values (Text)

def binding (s : Scope) (name : String) : Instruction V :=
  .read fun h =>
  if s.declaration.name = name then
    insist (decide (ObjectBox.lookup h name = some (.object s.layout.ctor)))
      (.done (str "function"))
  else
    insist (decide (s.localName = some name)) <|
    insist (decide (ObjectBox.lookup h name = none)) (.done (str "undefined"))

theorem binding_effect (s name h) :
    effect (binding s name) h = (s.binding h name).map fun v => (v,h) := by
  rw [binding,effect,Scope.binding]
  by_cases eq : s.declaration.name = name
  · rw [ite_eq_left eq,ite_eq_left eq]
    cases decide (ObjectBox.lookup h name = some (.object s.layout.ctor)) <;> rfl
  · rw [ite_eq_right eq,ite_eq_right eq]
    cases decide (s.localName = some name) <;>
      cases decide (ObjectBox.lookup h name = none) <;> rfl

def same (x y : V) : Instruction Unit :=
  if x = y then .done () else .blocked "unexpected class result"

theorem same_effect (x y h) : effect (same x y) h = (ClassShape.test h x y).map receipt := by
  rw [same,ClassShape.test]
  by_cases eq : x = y
  · rw [ite_eq_left eq,ite_eq_left eq]; rfl
  · rw [ite_eq_right eq,ite_eq_right eq]; rfl

def query (s : Scope) : Query → Instruction Unit
  | .binding x expected =>
    (binding s x).bind fun v => same v (.primitive (.text expected))
  | .slot name n =>
    .read fun h => fetch (ObjectBox.lookup h name) fun v => same v (num n)
  | .callable site expected =>
    (reference s site).bind fun r =>
    (read s r.1 r.2).bind fun
      | .object fn => fetch (s.find fn) fun _ => same (str "function") (.primitive (.text expected))
      | _ => .blocked "non-function member"
  | .access site invoke expected =>
    (reference s site).bind fun r =>
    (getter s r.1 r.2 invoke).bind fun v => same v (num expected)
  | .assign site value =>
    (reference s site).bind fun r => setter s r.1 r.2 (num value)
  | .inspect name => inspect s name
  | .own target k b => own s target k b
  | .throws target k b => blocked s target k b

theorem query_effect (s q h) :
    effect (query s q) h = (s.observe h q).map receipt := by
  cases q with
  | binding x expected =>
    rw [query,sequence,binding_effect,Scope.observe]
    cases s.binding h x with
    | none => rfl
    | some _ => exact same_effect ..
  | slot name n =>
    rw [query,effect,Scope.observe]
    cases ObjectBox.lookup h name with
    | none => rfl
    | some _ => exact same_effect ..
  | callable site expected =>
    rw [query,sequence,reference_effect,Scope.observe]
    cases s.reference h site with
    | none => rfl
    | some triple =>
      rcases triple with ⟨id,k,t⟩
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,read_effect]
      cases s.read t id k with
      | none => rfl
      | some pair =>
        rcases pair with ⟨v,u⟩
        cases v with
        | object fn =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases s.find fn with
          | none => rfl
          | some _ => exact same_effect ..
        | _ => rfl
  | access site invoke expected =>
    rw [query,sequence,reference_effect,Scope.observe]
    cases s.reference h site with
    | none => rfl
    | some triple =>
      rcases triple with ⟨id,k,t⟩
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,getter_effect]
      cases s.getter t id k invoke with
      | none => rfl
      | some pair => exact same_effect ..
  | assign site value =>
    rw [query,sequence,reference_effect,Scope.observe]
    cases s.reference h site with
    | none => rfl
    | some triple => rcases triple with ⟨id,k,t⟩; exact setter_effect ..
  | inspect => exact inspect_effect ..
  | own => exact own_effect ..
  | throws => exact blocked_effect ..

theorem observations (s qs h) :
    effect (Flow.Series.compile (query s) qs) h = (ClassShape.run s h qs).map receipt :=
  Flow.Linear.Commands.series (query_effect s) (fun _ => rfl) (fun _ _ _ => rfl) h qs

end JsProof.Test262.ClassShape.ShapeFlow
