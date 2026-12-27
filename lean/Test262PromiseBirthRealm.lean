import Test262PromiseBirthSyntax

/-!
A newTarget can be a bound function with its own throwing prototype accessor. The accessor checks its original receiver and empty argument list. An abrupt result retains a fresh projected Test262Error object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
set_option exponentiation.threshold 4096
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
open Objects (ObjectId Object)
open GeneratorMeta (fn functionProto key objectProto)
open PromiseSurface (ctor proto)

def startWorld := PromiseSurface.initial .plain
def global : ObjectId := startWorld.heap.nodes.length

def initial := (startWorld.fresh .plain {prototype := some objectProto}).2

def thisBinding (strict : Bool) : V := if strict then .undef else .object global

structure Trap where
  bound : ObjectId
  getter : ObjectId
  deriving Repr

structure State where
  world : World
  memory : Memory := {}
  trap : Option Trap := none
  live : Option ObjectId := none
  deriving Repr

def boundObject := fn functionProto "bound " 0
def getterObject := fn functionProto "get" 0
def prototypeKey := key "prototype"

def install (s : State) : Option State := do
  let (target,h) := s.world.fresh .ctor boundObject
  let (getter,h) := h.fresh .ordinary getterObject
  let o ← h.heap.node target
  let result ← Objects.Properties.define o prototypeKey {getter := some (some getter)}
  let t := {h with heap := h.heap.setNode target result}
  return {s with world := t,trap := some ⟨target,getter⟩}

def prepare (poison : Bool) : Option State :=
  if poison then install {world := initial} else some {world := initial}

def throwTestError (h : GeneratorMeta.Store) : Objects.Outcome Unit V :=
  let (id,t) := h.allocate {prototype := some objectProto}
  (.throwValue (.object id),t)

def State.call (s : State) : Objects.Calls Unit := fun fn receiver args h =>
  match s.trap with
  | some b =>
    if fn == b.getter && receiver == .object b.bound && args.isEmpty then
      throwTestError h
    else (.typeError,h)
  | none => (.typeError,h)

def State.resolve (s : State) : Site → Option (Option ObjectId)
  | .direct | .nullThis => some none
  | .prior => s.live.map (fun _ => none)
  | .native => some (some ctor)
  | .bound => s.trap.map (fun b => some b.bound)

def State.read (s : State) (target : ObjectId) :=
  Objects.get s.call s.world.heap target prototypeKey (.object target) 1

theorem ordinary_receiver (strict : Bool) :
    thisBinding strict = .undef ↔ strict = true := by
  cases strict
  · exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem intrinsic_read (poison : Bool) :
    ∃ s, prepare poison = some s ∧ s.world.role ctor = .ctor ∧
      s.read ctor = some (.normal (.object proto),s.world.heap) := by
  cases poison
  · exact ⟨{world := initial},rfl,rfl,rfl⟩
  · exact ⟨(install {world := initial}).get (by rfl),rfl,rfl,rfl⟩

def poisoned := (install {world := initial}).get (by rfl)

def bound : ObjectId := initial.heap.nodes.length
def explosive : ObjectId := bound + 1

theorem installed :
    prepare true = some poisoned ∧ poisoned.trap = some ⟨bound,explosive⟩ ∧
    poisoned.world.role bound = .ctor ∧ boundObject.own prototypeKey = none ∧
    PromiseSurface.own poisoned.world bound prototypeKey =
      some (.accessor (some explosive) none false false) ∧
    poisoned.read bound = some (throwTestError poisoned.world.heap) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.PromiseBirth
