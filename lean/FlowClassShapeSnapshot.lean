import FlowClassShapeReference
import FlowClassRetarget
import FlowIntrinsicSnapshot

/-! Reuse the descriptor snapshot plan from the intrinsic-property
    machine. Reads of get and set use the new descriptor object,
    leaving the accessor on the source object untouched. -/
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

def descriptor (id : ObjectId) : Instruction ObjectId :=
  Flow.RequestFree.embed (IntrinsicPlans.snapshot id Brand.ordinary.prototype (key "accessor"))

theorem descriptor_iff (id) : Flow.Effect.Implements machine (descriptor id)
    (fun h => snapshot h id) := by
  intro h i t
  rw [descriptor,Flow.RequestFree.runs_iff (src := IntrinsicPlans.system),
    IntrinsicPlans.snapshot_iff]
  constructor
  · intro found
    exact GeneratorMeta.repack found rfl
  · intro made
    obtain ⟨_,_,_,_,same,_⟩ := snapshot_iff.mp made
    exact same

def inspect (s : Scope) (name : String) : Instruction Unit :=
  .read fun h =>
  insist (s.owns h name) <|
  (receiver s .fresh).bind fun obj =>
  .read fun t => .write (put t "instance" (.object obj)) <|
  (receiver s .proto).bind fun proto =>
  (descriptor proto).bind fun id =>
  .read fun w => .write (put w "accessor" (.object id)) (.done ())

theorem inspect_effect (s name h) : effect (inspect s name) h = (s.inspect h name).map receipt := by
  rw [inspect,effect,Flow.Linear.test,Scope.inspect]
  cases s.owns h name with
  | false => rfl
  | true =>
    dsimp only [guard,Option.pure_def,Option.bind_eq_bind]
    rw [ite_eq_left (Eq.refl true)]
    dsimp only [Option.bind_some]
    rw [sequence,receiver_effect]
    cases s.receiver h .fresh with
    | none => rfl
    | some pair =>
      rcases pair with ⟨obj,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      rw [sequence,receiver_effect]
      cases s.receiver (put t "instance" (.object obj)) .proto with
      | none => rfl
      | some pair =>
        rcases pair with ⟨proto,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,effect_of_implements (descriptor_iff _)]
        cases snapshot u proto <;> rfl

def select (s : Scope) (target : Selection) : Instruction (ObjectId × Function) :=
  .read fun h =>
  fetch (ClassDefault.objectId h target.slot) fun owner =>
  (read s owner (key target.name)).bind fun
    | .object fn => fetch (s.find fn) fun f => .done (fn,f)
    | _ => .blocked "expected method or accessor"

def selected (s : Scope) (target : Selection) (h : World) : Option ((ObjectId × Function) × World) := do
  let owner ← ClassDefault.objectId h target.slot
  let (.object fn,t) ← s.read h owner (key target.name) | none
  let f ← s.find fn
  return ((fn,f),t)

theorem select_effect (s target h) : effect (select s target) h = selected s target h := by
  rw [select,effect,selected]
  cases ClassDefault.objectId h target.slot with
  | none => rfl
  | some owner =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,read_effect]
    cases s.read h owner (key target.name) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      cases v with
      | object fn =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases s.find fn <;> rfl
      | _ => rfl

def own (s : Scope) (target : Selection) (k : RestrictedKey) (present : Bool) : Instruction Unit :=
  (select s target).bind fun pair =>
  .read fun t =>
  fetch (t.node pair.1) fun obj =>
  insist (decide ((obj.own (key k.text)).isSome = present)) (.done ())

theorem own_effect (s target k present h) :
    effect (own s target k present) h = (s.inspectOwn h target k present).map receipt := by
  rw [own,sequence,select_effect,selected,Scope.inspectOwn]
  cases ClassDefault.objectId h target.slot with
  | none => rfl
  | some owner =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    cases s.read h owner (key target.name) with
    | none => rfl
    | some pair =>
      rcases pair with ⟨v,t⟩
      cases v with
      | object fn =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases s.find fn with
        | none => rfl
        | some f =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,effect]
          cases t.node fn with
          | none => rfl
          | some obj =>
            dsimp only [fetch,Option.bind_some]
            cases decide ((obj.own (key k.text)).isSome = present) <;> rfl
      | _ => rfl

end JsProof.Test262.ClassShape.ShapeFlow
