import Test262ApplyEffectsRead

/-!
A completed call decomposes into observable indexed reads,
OrdinaryCallBindThis and a target body. Any throw with an object list
comes from collection, since none of these target bodies throws.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

variable {m : Method} {strict : Bool} {body : Body} {h u t : Store}
  {self v : V} {i : ObjectId} {budget : Nat} {err : Option V} {args : List V}

def Returned (strict : Bool) (body : Body) (h : Store) (self : V) (i budget : Nat)
    (v : V) (t : Store) : Prop :=
  ∃ args s bound u,
    Collected ops h i budget args s ∧
    ArrayCallback.BindsThis box globalThis s strict self bound u ∧
    leave body u bound args = (.normal v,t)

theorem returned :
    runList m strict body h self (.object i) budget = some (.normal v,t) ↔
      Returned strict body h self i budget v t := by
  unfold runList
  rw [returned_iff (show active h target = true from rfl)]
  constructor
  · rintro ⟨vs,s,read,called⟩
    obtain ⟨⟨bound,w⟩,entered,eq⟩ := Assign.bind_some_iff.mp called
    exact ⟨vs,s,bound,w,read,ArrayCallback.bindThis_iff.mp entered,Option.some.inj eq⟩
  · rintro ⟨vs,s,bound,w,read,entered,left⟩
    refine ⟨vs,s,read,?_⟩
    have eq : enter strict s self = some (bound,w) := ArrayCallback.bindThis_iff.mpr entered
    unfold invoke
    dsimp only [guard,Bind.bind,Option.bind,Pure.pure]
    rw [eq]
    exact congrArg some left

theorem no_target_error :
    invoke strict body h target self args ≠ some (failure err,t) := by
  intro called
  obtain ⟨⟨bound,w⟩,_,eq⟩ := Assign.bind_some_iff.mp called
  cases body <;> cases err <;> cases eq

theorem failure_iff :
    runList m strict body h self (.object i) budget = some (failure err,t) ↔
      Failed ops h i budget err t := by
  unfold runList
  rw [aborted_iff (show active h target = true from rfl)]
  constructor
  · rintro (bad | ⟨_,_,_,impossible⟩)
    · exact bad
    exact False.elim (no_target_error impossible)
  · exact .inl

end JsProof.Test262.ApplyEffects
