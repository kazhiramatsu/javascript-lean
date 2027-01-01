import FlowClassCopyMethods
import Test262CopyRealm

/-! A getter may delete a property then write a sequence of other
    properties. Each update sees the heap returned by its predecessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CopyScripts.CopyFlow
open Values (Text Number)
open Objects (Key ObjectId Descriptor Object)
open Flow.Linear (effect machine expansion sequence runs_iff effect_of_implements)

abbrev Command := Flow.Linear.Code Realm
variable {h t : Realm} {i : ObjectId}

def missing : Flow.OrdinaryAccess.Dispatcher Locals Empty Empty :=
  fun _ _ _ => .done .typeError

def missingCall : Objects.Calls Locals := fun _ _ _ h => (.typeError,h)

theorem missing_iff : Flow.OrdinaryAccess.Dispatches machine missing missingCall :=
  fun _ _ _ => Flow.Effect.Implements.done _

def success : Objects.Completion Bool → Command Unit
  | .normal true => .done ()
  | _ => .blocked "property modification failed"

def store (id : ObjectId) (k : Key) (v : V) : Command Unit :=
  .read fun s => (Flow.OrdinaryAccess.set missing id k v (.object id) s.nodes.length).bind success

def unitAt (h : Realm) : Unit × Realm := ((),h)

theorem store_effect (id k v s) :
    effect (store id k v) s = (write s id k v).map unitAt := by
  rw [store,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff missing_iff ..)]
  change (Objects.set missingCall s id k v (.object id) s.nodes.length >>=
      fun r => effect (success r.1) r.2) =
    (Objects.set missingCall s id k v (.object id) s.nodes.length >>= fun
      | (.normal true,u) => some u
      | _ => none).map unitAt
  cases Objects.set missingCall s id k v (.object id) s.nodes.length with
  | none => rfl
  | some result => rcases result with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def edits (i : ObjectId) : List (Text × Literal) → Command V
  | [] => .done .undef
  | (name,lit)::tail =>
    (store i (.string name) lit.eval).bind fun _ => edits i tail

theorem edits_effect (id : ObjectId) {f : Realm → List (Text × Literal) → Option Realm}
    (empty : ∀ s, f s [] = some s)
    (step : ∀ s name lit xs, f s ((name,lit)::xs) =
      (write s id (.string name) lit.eval >>= fun u => f u xs))
    (s : Realm) (xs : List (Text × Literal)) :
    effect (edits id xs) s = (do return (.undef,← f s xs)) := by
  induction xs generalizing s with
  | nil => rw [empty]; rfl
  | cons pair xs ih =>
    rcases pair with ⟨name,lit⟩
    rw [edits,sequence,store_effect,step]
    cases write s id (.string name) lit.eval with
    | none => rfl
    | some next => exact ih next

def change (name : String) (erase : Text) (xs : List (Text × Literal)) : Command V :=
  .read fun h =>
    Flow.Linear.fetch (h.lookup name) fun id =>
    (.action (fun s => Properties.delete s id (.string erase))
      "delete" : Command (Objects.Completion Bool)).bind fun
      | .normal true => edits id xs
      | _ => .blocked "failed deletion"

theorem change_effect (name erase xs s) :
    effect (change name erase xs) s = Getter.run s (.change name erase xs) := by
  rw [change,effect,Flow.Linear.lookup,Getter.run]
  cases s.lookup name with
  | none => rfl
  | some id =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Flow.Linear.action]
    cases Properties.delete s id (.string erase) with
    | none => rfl
    | some result =>
      rcases result with ⟨⟨_|_⟩|_|_,u⟩ <;> try rfl
      simp only [Option.bind_eq_bind,Option.bind_some]
      exact edits_effect id (fun _ => rfl) (fun _ _ _ _ => rfl) u xs

end JsProof.Test262.CopyScripts.CopyFlow
