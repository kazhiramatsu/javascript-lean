import JModelArraySpeciesMethods
import FlowClassSpeciesSetup

/-! In the declaration form, the constructor exists before the
receiver array. In the inline form, its allocation follows the write
of the holder. Both cases install the symbol on the resolved holder. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesProperties (closure early)
open Test262.SpeciesScripts.SpeciesFlow (save save_effect array array_effect
  write write_effect own own_effect)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving)
variable {A : Type}

def newClosure (arity : Nat) : Code ObjectId :=
  let fn := SpeciesScripts.routine ArrayScripts.functionProto arity
  .read fun h =>
    let (i,t) := h.allocate fn
    .write t <| .read fun u =>
      let (proto,v) := u.allocate (SpeciesScripts.plainObject.put ArraySpecies.ctorKey
        (SpeciesScripts.ctorDescriptor i))
      .write v <| .read fun z =>
        .write (z.setNode i (fn.put SpeciesScripts.prototypeKey
          (.data (.object proto) true false false))) (.done i)

theorem closure_effect (arity h) : effect (newClosure arity) h = some (closure h arity) := rfl

theorem then_store {cmd : Code Unit} {next : Unit → Code A} {h : Realm}
    {out : Option Realm} {cont : Realm → Option (A × Realm)}
    (store : effect cmd h = out.map receipt)
    (rest : ∀ u, effect (next ()) u = cont u) :
    effect (cmd.bind next) h = (out >>= cont) := by
  rw [sequence,store]
  cases out with
  | none => rfl
  | some t => exact rest t

def prior : Option String → Code (Option ObjectId)
  | none => .done none
  | some name =>
    (newClosure 1).bind fun i =>
    (save true name (.object i)).bind fun _ => .done (some i)

theorem prior_effect (name h) : effect (prior name) h = early h name := by
  cases name with
  | none => rfl
  | some x =>
    rw [prior,sequence,closure_effect,early]
    cases closure h 1
    dsimp only [Bind.bind,Option.bind]
    exact then_store (save_effect ..) fun _ => rfl

def chooseActor : Option ObjectId → Code ObjectId
  | none => newClosure 1
  | some i => .done i

theorem choose_effect (prev h) :
    effect (chooseActor prev) h = some (match prev with
      | none => closure h 1
      | some i => (i,h)) := by
  cases prev <;> rfl

def setup (global : Option String) (source : String) (items : List SearchScripts.Scalar)
    (nested : Bool) (next : ObjectId → ObjectId → Code A) : Code A :=
  (prior global).bind fun prev =>
  (array items nested).bind fun
  | .object i =>
    (save true source (.object i)).bind fun _ =>
    (write (.name source) ArraySpecies.ctorKey (.record none)).bind fun _ =>
    .read fun d => fetch (SpeciesScripts.Reference.resolve d (.ctor source)) fun holder =>
    (chooseActor prev).bind fun fn =>
    (own holder ArraySpecies.speciesKey (.object fn)).bind fun _ => next fn i
  | _ => .blocked "expected fresh source array"

theorem setup_effect {next : ObjectId → ObjectId → Code A}
    {f : ObjectId → ObjectId → Realm → Option (A × Realm)}
    (after : ∀ actor i t, effect (next actor i) t = f actor i t)
    (global source items nested h) :
    effect (setup global source items nested next) h = (do
      let (prev,a) ← early h global
      let (.object i,b) ← SpeciesScripts.literal a items nested | none
      let c ← SpeciesScripts.bind true b source (.object i)
      let d ← SpeciesScripts.write c (.name source) ArraySpecies.ctorKey (.record none)
      let holder ← SpeciesScripts.Reference.resolve d (.ctor source)
      let (actor,e) := match prev with
        | none => closure d 1
        | some fn => (fn,d)
      let t ← SpeciesScripts.own e holder ArraySpecies.speciesKey (.object actor)
      f actor i t) := by
  rw [setup]
  apply receiving (prior_effect ..)
  intro prev a
  apply receiving (array_effect ..)
  intro v b
  cases v with
  | object i =>
    apply then_store (save_effect ..)
    intro c
    apply then_store (write_effect ..)
    intro d
    rw [effect]
    apply Flow.Linear.Query.Reads.visit
    intro holder
    rw [sequence,choose_effect]
    cases prev with
    | none =>
      cases closure d 1
      dsimp only [Bind.bind,Option.bind]
      exact then_store (own_effect ..) fun _ => after _ _ _
    | some fn => exact then_store (own_effect ..) fun _ => after _ _ _
  | _ => rfl

end JsProof.JSCert.Registered.SpeciesPropertyVM
