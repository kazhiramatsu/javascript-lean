import FlowClassPrototypeTrap

/-! The public operations have different contracts. A false internal
    result is preserved by Reflect and becomes TypeError for Object.
    A thrown completion in either case retains the trap's final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrototypeGraph
open Objects (Heap ObjectId Object)
open Objects.Prototypes (replace encode decode)
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
open Objects.Proxies (Hooks inert)
open Objects (strictResult)

variable {m : Methods S Q R} {hooks : Hooks S}

def reflect (hooks : Hooks S) (m : Methods S Q R)
    (target proposal : Objects.Value) : Code S Q R Bool :=
  match target,decode proposal with
  | .object i, some proto => internal hooks m i proto
  | _,_ => .done .typeError

theorem reflect_iff (ok : Matches sys m hooks) (target proposal) :
    Implements sys (reflect hooks m target proposal)
      (fun h => Objects.Prototypes.reflect hooks h target proposal) := by
  intro h result t
  dsimp only [reflect,Objects.Prototypes.reflect]
  cases target with
  | object i =>
    cases decode proposal with
    | some proto => exact internal_iff ok i proto
    | none => exact Implements.done _
  | _ => exact Implements.done _

def strict (target : Objects.Value) (op : Code S Q R Bool) : Code S Q R Objects.Value :=
  op.bind fun status => .read fun t =>
    let out := strictResult target (status,t)
    .write out.2 (.done out.1)

def objectSet (hooks : Hooks S) (m : Methods S Q R)
    (target proposal : Objects.Value) : Code S Q R Objects.Value :=
  match target,decode proposal with
  | .primitive .undef,_ | .primitive .null,_ | _,none => .done .typeError
  | .object i,some proto => strict target (internal hooks m i proto)
  | _,_ => .done (.normal target)

theorem object_iff (ok : Matches sys m hooks) (target proposal) :
    Implements sys (objectSet hooks m target proposal)
      (fun h => Objects.Prototypes.objectSet hooks h target proposal) := by
  intro h result t
  dsimp only [objectSet,Objects.Prototypes.objectSet]
  cases decode proposal with
  | none => cases target with
    | primitive d => cases d <;> exact Implements.done _
    | _ => exact Implements.done _
  | some proto =>
    cases target with
    | object i => exact ObjectEffect.map (internal_iff ok i proto) (strictResult (.object i))
    | primitive d => cases d <;> exact Implements.done _
    | symbol => exact Implements.done _

def silent : Methods S Q R :=
  ⟨fun _ => .done (.normal none),fun _ _ _ _ => .done .typeError⟩

theorem silent_iff : Matches sys silent inert :=
  ⟨fun _ => Implements.done _,fun _ _ _ _ => Implements.done _⟩

theorem denied (ok : Matches sys m hooks) {id proto h t}
    (no : Runs sys (internal hooks m id proto) h (.normal false) t) :
    Runs sys (reflect hooks m (.object id) (encode proto)) h (.normal false) t ∧
    Runs sys (objectSet hooks m (.object id) (encode proto)) h .typeError t := by
  have failed := (internal_iff ok id proto).mp no
  dsimp only at failed
  refine ⟨?_,(object_iff ok ..).mpr ?_⟩
  · cases proto <;> exact no
  · cases proto with
    | none =>
      change (Objects.Prototypes.internalSet hooks h id none).map _ = _
      rw [failed]; rfl
    | some p =>
      change (Objects.Prototypes.internalSet hooks h id (some p)).map _ = _
      rw [failed]; rfl

end JsProof.Flow.PrototypeGraph
