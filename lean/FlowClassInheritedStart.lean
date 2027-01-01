import FlowClassSearchEffectsInput
import Test262Inherited

/-! Allocate the initial constructor, its prototype object and each
    function declared by the script in declaration order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.InheritedScripts.InheritFlow
open Objects CallbackScripts
open Flow (Runs)
open Flow.Linear (effect sequence emit insist fetch)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (allow found given receiving changed)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code Realm

def allocate (obj : Object) : Code ObjectId := emit fun h => h.allocate obj

def save (name : String) (v : V) : Code Unit :=
  emit fun h => ((),SearchEffects.bindName h name v)

def declare : Code Unit :=
  (allocate ((routine 0).put protoKey (.data (.object (ctor+1)) true false false))).bind fun id =>
  (allocate {
    prototype := some ArrayScripts.objectProto,
    properties := [(ctorKey,.data (.object id) true false true)]}).bind fun _ =>
  save "foo" (.object id)

theorem declared_effect : effect declare initial = some ((),declared) := rfl

def registerOne (fs : Table) (nm : String) (body : Callback) : Code Table :=
  insist (!(fs.any fun b => b.name == nm)) <|
    (allocate (routine body.params.length)).bind fun i =>
    (save nm (.object i)).bind fun _ => .done (⟨nm,i,body⟩ :: fs)

theorem registered (fs nm body h) :
    effect (registerOne fs nm body) h = register fs h nm body := by
  rw [registerOne,register]
  apply Flow.Linear.Gate.allowed
  intro _
  rfl

def declarations (fs : Table) : List Statement → Code Table
  | [] => .done fs
  | .declaration nm b :: rest => (registerOne fs nm b).bind fun next =>
      declarations next rest
  | _ :: rest => declarations fs rest

theorem declarations_effect (fs h ss) :
    effect (declarations fs ss) h = instantiate fs h ss := by
  induction ss generalizing h fs with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | declaration nm body =>
      rw [declarations,instantiate]
      apply receiving (registered fs nm body h)
      intro _ _
      exact ih _ _
    | _ => exact ih _ _

end JsProof.Test262.InheritedScripts.InheritFlow
