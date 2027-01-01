import Test262ClassInit
import FlowClassCall

/-!
Install methods first. Each initializer runs in the current receiver's
frame. Only normal completion reaches the field definition and remaining
layers, including in derived classes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

def methods (r owner : ObjectId) : List (String × Slot) → Operation Unit
  | [] => .done (.normal ())
  | (label,slot)::rest =>
    Flow.ObjectEffect.next
      (Flow.ObjectEffect.lift (fun h => some (install h ⟨r,owner,label⟩ slot)))
      (fun _ => methods r owner rest)

theorem methods_iff (r owner : ObjectId) (ms : List (String × Slot)) :
    Implements machine (methods r owner ms) (fun h => some (addMethods r owner h ms)) := by
  induction ms with
  | nil => exact Implements.done _
  | cons m ms ih =>
    obtain ⟨label,slot⟩ := m
    intro h out t
    have run := @Flow.ObjectEffect.chain Memory Dispatch Reply Unit Unit machine
      _ (fun _ => methods r owner ms) _ (fun _ s => some (addMethods r owner s ms))
      (Flow.ObjectEffect.atomic (fun s => some (install s ⟨r,owner,label⟩ slot))) (fun _ => ih)
    rw [methods,run]
    dsimp only [addMethods,Objects.Compound.chain]
    rcases install h ⟨r,owner,label⟩ slot with ⟨_|_|_,_⟩ <;> rfl

def fields (n : Nat) (r owner : ObjectId) : List Field → Operation Unit
  | [] => .done (.normal ())
  | field::rest =>
    Flow.ObjectEffect.next (action n ⟨owner,r,.undef⟩ field.init) fun v =>
    Flow.ObjectEffect.next (Flow.ObjectEffect.lift (defineField r owner field v)) fun _ =>
    fields n r owner rest

theorem fields_iff (n : Nat) (r owner : ObjectId) (fs : List Field) :
    Implements machine (fields n r owner fs) (fun h => initFields (applyCode n) r owner h fs) := by
  induction fs with
  | nil => exact Implements.done _
  | cons f rest ih =>
    exact Flow.ObjectEffect.chain (action_iff (calls n) ⟨owner,r,.undef⟩ f.init)
      (k := fun v => Flow.ObjectEffect.next (Flow.ObjectEffect.lift (defineField r owner f v))
        (fun _ => fields n r owner rest))
      (g := fun v h => Objects.Compound.chain (defineField r owner f v h)
        (fun _ s => initFields (applyCode n) r owner s rest))
      (fun v => Flow.ObjectEffect.chain (Flow.ObjectEffect.atomic (defineField r owner f v))
        (fun _ => ih))

def layer (n : Nat) (r : ObjectId) (part : Layer) : Operation Unit :=
  Flow.ObjectEffect.next (methods r part.owner part.methods)
    (fun _ => fields n r part.owner part.fields)

theorem layer_iff (n : Nat) (r : ObjectId) (part : Layer) :
    Implements machine (layer n r part) (fun h => initLayer (applyCode n) r h part) :=
  Flow.ObjectEffect.chain (methods_iff r part.owner part.methods)
    (fun _ => fields_iff n r part.owner part.fields)

def layers (n : Nat) (r : ObjectId) : List Layer → Operation Unit
  | [] => .done (.normal ())
  | part::rest => Flow.ObjectEffect.next (layer n r part) (fun _ => layers n r rest)

theorem layers_iff (n : Nat) (r : ObjectId) (parts : List Layer) :
    Implements machine (layers n r parts) (fun h => initializeAll (applyCode n) r h parts) := by
  induction parts with
  | nil => exact Implements.done _
  | cons part rest ih => exact Flow.ObjectEffect.chain (layer_iff n r part) (fun _ => ih)

def allocate (proto : Option ObjectId) : ProgramStep ObjectId :=
  .action (fun h => some (h.allocate {prototype := proto})) "allocate receiver"

def instanceOf (n : Nat) (cls : Installed) : Operation ObjectId :=
  (allocate (some cls.proto)).bind fun r =>
  transform (layers n r cls.layers) (Outcome.map (fun _ => r))

theorem instance_iff (n : Nat) (cls : Installed) :
    Implements machine (instanceOf n cls) (fun h =>
      let p := h.allocate {prototype := some cls.proto}
      (initializeAll (applyCode n) p.1 p.2 cls.layers).map (Outcome.map (fun _ => p.1))) :=
  Implements.bind (Implements.action (fun h : Store => some (h.allocate {prototype := some cls.proto}))
    "allocate receiver") (fun r =>
      transformed (layers_iff n r cls.layers) (Outcome.map (fun _ => r)))

def make (n : Nat) (name : String) : Operation ObjectId :=
  fetch (fun h => lookup name h.extra.classes) (instanceOf n)

theorem map_result {α β : Type} (x : Option α) (g : α → β) (y : β) :
    x.map g = some y ↔ (do let a ← x; return g a) = some y := by
  cases x <;> rfl

theorem make_iff (n : Nat) (name : String) :
    Implements machine (make n name) (fun h => construct (applyCode n) h name) := by
  intro h a t
  dsimp only [construct,make,fetch]
  rw [Runs.read_iff]
  cases lookup name h.extra.classes with
  | none => exact Implements.blocked _
  | some cls =>
    rw [choose,instance_iff]
    exact map_result _ _ _

end JsProof.Test262.Classes.ClassFlow
