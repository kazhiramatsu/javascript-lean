import FlowClassSpeciesWrite

/-! Species accessors require a descriptor containing a single
    callable getter. Record installation commits on the resolved object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def store (f : Realm → Option Realm) : Code Unit :=
  .read fun h => fetch (f h) fun t => .write t (.done ())

theorem store_effect (f h) : effect (store f) h = (f h).map receipt := by
  rw [store,effect]
  cases f h <;> rfl

def accessor (r : Reference) (k : Key) (init : Initializer) : Code Unit :=
  .read fun h => fetch (r.resolve h) fun id =>
    (input init).bind fun
      | .object desc => .read fun t => fetch (t.node desc) fun o =>
        match o.properties with
        | [(key,.data (.object getter) ..)] =>
          insist (key == descKey && callable t (.object getter))
            (store fun s => install s id k getter)
        | _ => .blocked "invalid descriptor fields"
      | _ => .blocked "invalid descriptor"

theorem accessor_effect (r k init h) :
    effect (accessor r k init) h = (SpeciesScripts.accessor h r k init).map receipt := by
  rw [accessor,effect,SpeciesScripts.accessor]
  apply found
  intro id
  apply Flow.Linear.Gate.value (input_effect init h)
  intro x t
  cases x with
  | object desc =>
    rw [effect]
    apply found
    intro o
    cases o.properties with
    | nil => rfl
    | cons p rest =>
      obtain ⟨key,d⟩ := p
      cases d with
      | accessor => rfl
      | data v =>
        cases v with
        | object getter =>
          cases rest with
          | cons => rfl
          | nil =>
            apply allow
            intro _
            exact store_effect _ _
        | _ => rfl
  | _ => rfl

def save (fresh : Bool) (name : String) (value : V) : Code Unit :=
  .read fun h =>
    insist (fresh == (lookup h name).isNone) <| .write (put h name value) (.done ())

theorem save_effect (fresh name value h) :
    effect (save fresh name value) h = (bind fresh h name value).map receipt := by
  rw [save,effect,bind]
  exact allow fun _ => rfl

def revoke (name : String) : Code Unit :=
  .read fun h => fetch (objectNamed h name) fun record =>
    store fun s => SpeciesScripts.revoke s record

theorem revoke_effect (name h) :
    effect (revoke name) h = (step h (.revoke name)).map receipt := by
  rw [revoke,effect,step]
  apply found
  exact fun _ => store_effect _ _

end JsProof.Test262.SpeciesScripts.SpeciesFlow
