import FlowModuleDeferredCache
import Test262ModuleDeferredRun

/-!
Compile total actions on deferred namespace cells. An abrupt result
propagates with the updated state. An empty catch handler suppresses
the exception without discarding that state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredComposition
open ModuleDeferred (Cell Body Action Linked)
open Flow (Plan Runs)
open Flow.Effect (onSuccess)

abbrev Code (S A : Type) := Program S Runtime.Error (ModuleDeferred.Result A)
abbrev System (S : Type) := Machine S Runtime.Error

variable {S A B : Type} {sys : System S} {x : Code S A} {f : Action S A}

def Models (sys : System S) (x : Code S A) (f : Action S A) : Prop :=
  ∀ {s v t}, Runs sys x s v t ↔ f s = (v,t)

theorem Models.effect (law : Models sys x f) :
    Flow.Effect.Implements sys x (fun s => some (f s)) := by
  intro s a t
  rw [law,Option.some.injEq]

theorem Models.pure (a : A) : Models sys (.done (.ok a)) (ModuleDeferred.finish a) := by
  intro s r t
  rw [Flow.Runs.done_iff,ModuleDeferred.finish,Prod.mk.injEq]

theorem Models.raise (e : Runtime.Error) :
    Models (A := A) sys (.done (.error e)) (ModuleDeferred.raise e) := by
  intro s r t
  rw [Flow.Runs.done_iff,ModuleDeferred.raise,Prod.mk.injEq]

theorem Models.continue {k : A → Code S B} {g : A → Action S B}
    (a : Models sys x f) (b : ∀ v, Models sys (k v) (g v)) :
    Models sys (onSuccess x k) (ModuleDeferred.next f g) := by
  intro s r t
  have h := Flow.Effect.Implements.success (next := fun v s => some (g v s)) a.effect
    (fun v => Models.effect (b v)) (s := s) (a := r) (t := t)
  rw [h,Flow.Effect.andThen,ModuleDeferred.next]
  rcases f s with ⟨_|_,_⟩ <;> exact Option.some.injEq _ _ |>.to_iff

def discard (x : Code S A) : Code S Unit := onSuccess x fun _ => .done (.ok ())

theorem Models.discard (h : Models sys x f) :
    Models sys (discard x) (ModuleDeferred.ignoreValue f) :=
  h.continue fun _ => Models.pure ()

def enforce (x : Code S Bool) : Code S Unit :=
  onSuccess x fun ok => if ok then .done (.ok ()) else .done (.error .typeError)

theorem Models.enforce {x : Code S Bool} {f : Action S Bool} (h : Models sys x f) :
    Models sys (enforce x) (ModuleDeferred.checked f) := by
  apply h.continue
  intro b
  cases b
  · exact Models.raise .typeError
  · exact Models.pure ()

def caught (x : Code S Unit) : Code S Unit :=
  x.bind fun _ => .done (.ok ())

theorem Models.caught {x : Code S Unit} {f : Action S Unit} (h : Models sys x f) :
    Models sys (caught x) (ModuleDeferred.caught f) := by
  intro s r t
  rw [ModuleDeferredComposition.caught,Flow.Runs.bind_iff,ModuleDeferred.caught]
  rcases eq : f s with ⟨v,u⟩
  constructor
  · rintro ⟨a,z,run,last⟩
    cases last
    have pair := eq.symm.trans (h.mp run)
    cases pair
    rfl
  · intro ok
    cases ok
    exact ⟨v,_,h.mpr eq,.done⟩

theorem activated {body : Body S} (impl : Handles sys body) :
    Models sys force (ModuleDeferred.evaluate body) := fun {_ _ _} => force_iff impl

end JsProof.Test262.ModuleDeferredComposition
