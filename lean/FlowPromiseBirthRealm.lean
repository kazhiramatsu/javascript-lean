import FlowPromiseSurfaceStart
import Test262PromiseBirthRules

/-! The poisoned realm creates the bound constructor and the getter
before installing the own descriptor. The getter checks the receiver
and argument list before allocating a fresh thrown object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBirthComposition
open PromiseBirth
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def installTrap : Code World Trap :=
  .read fun start =>
    let (target,h) := start.fresh .ctor boundObject
    .write h <| .read fun current =>
      let (getter,h) := current.fresh .ordinary getterObject
      .write h <| .read fun actual =>
        fetch (actual.heap.node target) fun o =>
          fetch (Objects.Properties.define o prototypeKey {getter := some (some getter)}) fun d =>
            .write {actual with heap := actual.heap.setNode target d} (.done ⟨target,getter⟩)

def setup (poison : Bool) : Query.Op State :=
  if poison then (isolate initial installTrap).bind fun p =>
    .done {world := p.2, trap := some p.1}
  else .done {world := initial}

theorem setup_eq (poison : Bool) : eval (setup poison) = prepare poison := by
  cases poison with
  | false => rfl
  | true =>
    rw [setup,ite_eq_left rfl,Query.bind,Query.run,installTrap,effect,effect,effect,effect,effect]
    rfl

def callback (s : State) : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty :=
  fun id v args =>
    match s.trap with
    | some b =>
      if id == b.getter && v == .object b.bound && args.isEmpty then
        .read fun h =>
          let (e,t) := h.allocate {prototype := some GeneratorMeta.objectProto}
          .write t (.done (.throwValue (.object e)))
      else .done .typeError
    | none => .done .typeError

theorem dispatches (s : State) :
    Flow.OrdinaryAccess.Dispatches machine (callback s) s.call := by
  intro id v args h r t
  rw [runs_iff]
  dsimp only [callback,State.call]
  cases s.trap with
  | none => rfl
  | some b => dsimp only; cases (id == b.getter && v == .object b.bound && args.isEmpty) <;> rfl

def readParent (s : State) (id : ObjectId) : Query.Op (Objects.Outcome Unit V) :=
  isolate s.world.heap <| Flow.OrdinaryAccess.get (callback s) id prototypeKey (.object id) 1

theorem read_eq (s : State) (id : ObjectId) : eval (readParent s id) = s.read id := by
  rw [readParent,Query.run]
  exact effect_of_implements
    (Flow.OrdinaryAccess.get_iff (dispatches s) id prototypeKey (.object id) 1) s.world.heap

end JsProof.Test262.PromiseBirthComposition
