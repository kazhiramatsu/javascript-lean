import Test262HeritageNative
import SuperCall

/-!
ECMA-262 §§9.1.1.3.4, 10.2.2, 13.3.7.1, 15.7.14.
The default derived constructor passes its original argument list to the
superconstructor. An explicit super call goes through BindThisValue.
A bare return needs an initialized this binding.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

structure Frame where
  world : World
  receiver : Option ObjectId := none
  deriving Repr

def finish (s : Frame) (v : Datum) : ResultOf ObjectId :=
  if v = .undef then
    match s.receiver with
    | none => (.error (.thrown .reference),s.world)
    | some id => (.ok id,s.world)
  else (.error (.thrown .typeError),s.world)

def superId (w : World) (target : ObjectId) : Option ObjectId :=
  (w.heap.node target).bind Object.prototype

def defaultCall (w : World) (target : ObjectId) (arg : Input) : ResultOf ObjectId :=
  match superId w target with
  | none => (.error .unsupported,w)
  | some fn =>
    if fn = w.root.ctor then native w fn arg target else (.error .unsupported,w)

abbrev Ops := SuperCall.Ops Frame Fault ObjectId Input ObjectId

def operations (target root : ObjectId) (arg : Input) : Ops where
  lookup s := match superId s.world target with
    | none => (.error .unsupported,s)
    | some fn => (.ok fn,s)
  arguments s := (.ok arg,s)
  constructor fn := decide (fn = root)
  typeError := .unsupported
  construct s fn input newTarget :=
    let (completion,w) := native s.world fn input newTarget
    (completion,{s with world := w})
  bindThis s id :=
    match s.receiver with
    | none => (.ok (),{s with receiver := some id})
    | some _ => (.error (.thrown .reference),s)
  elements s _ := (.ok (),s)

/-- No field or method declarations are admitted in this profile. -/
theorem no_elements (w : World) (target obj : ObjectId) :
    initLayer (applyCode 1) obj w.heap {owner := target} = some (.normal (),w.heap) := rfl

def close : SuperCall.Receipt Frame Fault ObjectId → ResultOf ObjectId
  | (.stopped _ error,s) | (.initializer _ error,s) => (.error error,s.world)
  | (.normal _,s) => finish s .undef

def explicitCall (w : World) (target : ObjectId) (arg : Input) : ResultOf ObjectId :=
  close (SuperCall.run (operations target w.root.ctor arg) target {world := w})

theorem explicit_trace (w : World) (target : ObjectId) (arg : Input) :
    ∃ receipt, SuperCall.Evaluates (operations target w.root.ctor arg)
      target {world := w} receipt ∧ explicitCall w target arg = close receipt :=
  ⟨_,SuperCall.run_iff.mp rfl,rfl⟩

/-- On an initially unbound frame and with no instance elements,
    forwarding identical actual arguments yields the same completion. -/
theorem forwarding (w : World) (target : ObjectId) (arg : Input) :
    explicitCall w target arg = defaultCall w target arg := by
  simp only [explicitCall,SuperCall.run,operations,defaultCall]
  cases link : superId w target with
  | none => rfl
  | some fn =>
    dsimp only
    by_cases actual : fn = w.root.ctor
    · rw [ite_eq_left actual,decide_eq_true actual]
      cases out : native w fn arg target with
      | mk result next => cases result <;> rfl
    · rw [ite_eq_right actual,decide_eq_false actual]
      rfl

def passParam : Input → Input
  | .absent => .undef
  | v => v

def construct (w : World) (target : ObjectId) (arg : Input) : Body → ResultOf ObjectId
  | .default => defaultCall w target arg
  | .empty => finish {world := w} .undef
  | .returns v => finish {world := w} v
  | .superEmpty => explicitCall w target .absent
  | .forward _ => explicitCall w target (passParam arg)

theorem uninitialized (w : World) (target : ObjectId) (arg : Input) :
    construct w target arg .empty = (.error (.thrown .reference),w) ∧
    construct w target arg (.returns .undef) = (.error (.thrown .reference),w) :=
  ⟨rfl,rfl⟩

theorem primitive_return (w : World) (target : ObjectId) (arg : Input)
    (v : Datum) (other : v ≠ .undef) :
    construct w target arg (.returns v) = (.error (.thrown .typeError),w) := by
  rw [construct,finish,ite_eq_right other]

theorem defaults_use_parent {w target args id final}
    (ok : defaultCall w target args = (.ok id,final)) :
    superId w target = some w.root.ctor ∧
      native w w.root.ctor args target = (.ok id,final) := by
  rw [defaultCall] at ok
  cases link : superId w target with
  | none => rw [link] at ok; cases ok
  | some fn =>
    rw [link] at ok
    change (if fn = w.root.ctor then native w fn args target
      else (.error .unsupported,w)) = _ at ok
    split at ok
    · rename_i valid
      rw [valid] at ok
      exact ⟨congrArg some valid,ok⟩
    · cases ok

def Body.supplied (arg : Input) : Body → Option Input
  | .default => some arg
  | .superEmpty => some .absent
  | .forward _ => some (passParam arg)
  | _ => none

theorem successful_parent {w target arg body id final}
    (ok : construct w target arg body = (.ok id,final)) :
    ∃ args, body.supplied arg = some args ∧ superId w target = some w.root.ctor ∧
      native w w.root.ctor args target = (.ok id,final) := by
  cases body with
  | empty => cases ok
  | returns value =>
    rw [construct,finish] at ok
    split at ok <;> cases ok
  | default => exact ⟨arg,rfl,defaults_use_parent ok⟩
  | superEmpty =>
    rw [construct,forwarding] at ok
    exact ⟨.absent,rfl,defaults_use_parent ok⟩
  | forward =>
    rw [construct,forwarding] at ok
    exact ⟨passParam arg,rfl,defaults_use_parent ok⟩

theorem successful_edges {w target arg body id final proto base obj}
    (ok : construct w target arg body = (.ok id,final))
    (read : fromConstructor w.heap target = some proto)
    (node : w.heap.node proto = some obj) (parent : obj.prototype = some base) :
    w.heap.node id = none ∧ Reach final.heap id proto ∧ Reach final.heap id base := by
  obtain ⟨_,_,_,executed⟩ := successful_parent ok
  exact ⟨(native_fresh executed).1,native_preserves_heritage executed read node parent⟩

end JsProof.Test262.Heritage
