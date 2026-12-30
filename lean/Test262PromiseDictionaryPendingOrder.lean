import Test262PromiseDictionaryPendingRead
import Test262PromiseDictionaryInputs

/-!
Build promise slots and explicit captured resolving functions in source order. Manual calls are queued as synchronous settlements after the combinator subscribes. A deferred rejection originates in a separate reaction of Promise.resolve().then(...).
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryPending
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary.Inputs (World error allocate plain object immediate)
open PromiseDictionaryNative (Input Settlement attach)

def saved := Async.Value.object error

def single (delay : Bool) : Option Input := do
  let (id,t) := allocate {}
  let q ← if delay then do
      let (_,u) ← immediate t false (.scalar .undef)
      attach u.jobs t.jobs.fresh (.delayedReject 0 saved)
    else t.jobs.settle 0 (.rejected saved)
  object {t with jobs:=q} (plain.put (key "key") (.fresh (.object id)))

abbrev Controllers := List (String × Nat × Bool)
structure Saved where
  world : World := {}
  input : Object := plain
  controllers : Controllers := []

def enter (s : Saved) (x : Binding) : Option Saved := do
  guard ((PromiseMethod.lookup x.name s.controllers).isNone && (s.input.own (key x.keyName)).isNone)
  let (id,t) := allocate s.world
  let record := (x.name,s.world.jobs.fresh,x.reject)
  return ⟨t,s.input.put (key x.keyName) (.fresh (.object id)),record::s.controllers⟩

def collect (s : Saved) : List Binding → Option Saved
  | [] => some s
  | x::xs => do collect (← enter s x) xs

def argument (ok : Bool) : Argument → Option Async.Value
  | .literal d => some (.scalar d)
  | .saved => if ok then some saved else none

def action (refs : Controllers) (ok : Bool) (i : Instruction) : Option Settlement := do
  let (target,reject) ← PromiseMethod.lookup i.1 refs
  let v ← argument ok i.2
  return (target,if reject then .rejected v else .fulfilled v)

def actions (refs : Controllers) (ok : Bool) : List Instruction → Option (List Settlement)
  | [] => some []
  | i::xs => do
    let a ← action refs ok i
    return a::(← actions refs ok xs)

def prepare : Work → Option Input
  | .only defer => single defer
  | .many ok bindings calls => do
    let t ← collect {} bindings
    let steps ← actions t.controllers ok calls
    object t.world t.input steps

theorem action_identity {refs : Controllers} {name : String} {id : Nat} {reject : Bool}
    (ok : PromiseMethod.lookup name refs = some (id,reject)) (d : Datum) :
    action refs false (name,.literal d) =
      some (id,if reject then .rejected (.scalar d) else .fulfilled (.scalar d)) := by
  unfold action
  dsimp only
  rw [ok]
  rfl

theorem immediate_reject :
    ∃ x, single false = some x ∧ x.jobs.queue = [] ∧ x.jobs.lookup 0 = some (.settled (.rejected saved)) ∧
      x.jobs.unhandled = [0] := ⟨_,rfl,rfl,rfl,rfl⟩

theorem delayed_reject :
    ∃ x, single true = some x ∧
      x.jobs.queue = [(.delayedReject 0 saved 2,PromiseDictionaryNative.success)] ∧
      x.jobs.lookup 0 = some (.pending []) ∧ x.jobs.unhandled = [] := ⟨_,rfl,rfl,rfl,rfl⟩
end JsProof.Test262.PromiseDictionaryPending
